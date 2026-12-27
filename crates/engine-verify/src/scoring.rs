//! Adjustable relative scoring profiles (Mohamed's order,
//! 2026-12-18).
//!
//! The engine has two layers, and only one of them is adjustable:
//!
//! * **Fixed core.** The proven unique ideal solution and the
//!   deterministic right/wrong verdict against it
//!   ([`crate::verify::WriteResult::verdict`]). No profile can
//!   change the verdict, make a non-ideal reply pass, or make the
//!   exact ideal fail. The full grade (relative score 1.0) is
//!   reserved for the exact ideal under every profile.
//! * **Adjustable relative layer.** How much each kind of
//!   violation *costs* in the relative score of an imperfect
//!   reply: content cell mismatches, rule violations (per rule
//!   kind), form issues (per form-issue kind), and a semantically
//!   wrong answer. If a user disputes the relative measurement,
//!   the dispute is about these points -- the scoring profile --
//!   never about what the correct solution is.
//!
//! A [`ScoringProfile`] is validated before use: every weight
//! must be finite and non-negative. Under any valid profile,
//! more violations never raise the relative score
//! (monotonicity; proven in `lean/ConfigurableScoring.lean` for
//! the abstract model, fuzz-tested here for the code). Zero
//! weights are allowed: they collapse distinctions in the
//! relative layer only, never the verdict.
//!
//! The default profile reproduces the engine's historical
//! behaviour exactly: cell-first closeness ordering (verdict,
//! content cells matching, contentful rules, fewer form issues)
//! and a relative score equal to the content score (capped
//! strictly below 1.0 for any non-exact reply, per the fixed
//! core invariant above).
//!
//! [`Violations`] are validated for internal consistency before
//! scoring, exactly like profiles: contradictory counts (for
//! example a form-error map summing to 2 beside
//! `form_issue_count == 0`) are rejected loudly, never silently
//! repaired and never read as the exact ideal. Audit
//! 2026-12-20 found that contradiction previously yielded
//! `exact_ideal == true`, a positive penalty, and relative
//! score 1.0 at the same time, because exactness read the form
//! count but not the form map.
//!
//! Huge counts (audit 2026-12-20): the checked-add branches of
//! [`Violations::validate`] reject overflow loudly (form-map
//! sum, rule-map sum, matching + mismatches, contentful +
//! rule violations, all probed near `usize::MAX`). Consistent
//! counts above `i64::MAX` still score: the `i64` closeness
//! components saturate at `i64::MAX` instead of wrapping
//! (a wrapping cast read `usize::MAX` form issues as the
//! *best* form component, +1, and negating 2^63 panicked in
//! debug / wrapped in release), and a penalty overflowing
//! `f64` caps at `f64::MAX` instead of `inf` (which also
//! serialised as invalid JSON). Both saturations are monotone
//! -- they can tie beyond the cap, never invert an ordering
//! or raise a score. The public map-sum helpers
//! ([`Violations::rule_violation_count`],
//! [`Violations::form_violation_count`]) panic loudly on
//! overflow in every build profile rather than wrapping in
//! release; such counts are exactly what `validate` rejects.

use crate::verify::WriteResult;
use engine_core::program::RULE_KINDS;
use engine_core::{json_f64, json_str};
use std::collections::BTreeMap;

/// Which component leads the profile closeness ordering after
/// the verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ordering {
    /// Verdict, content cells matching, contentful rules, form.
    /// The historical engine ordering (default).
    CellFirst,
    /// Verdict, contentful rules, content cells matching, form.
    RuleFirst,
}

impl Ordering {
    /// Stable string name used in profile JSON.
    pub fn as_str(&self) -> &'static str {
        match self {
            Ordering::CellFirst => "cell_first",
            Ordering::RuleFirst => "rule_first",
        }
    }

    /// Parse the JSON name; unknown names are rejected.
    pub fn parse(s: &str) -> Result<Ordering, String> {
        match s {
            "cell_first" => Ok(Ordering::CellFirst),
            "rule_first" => Ok(Ordering::RuleFirst),
            other => Err(format!(
                "unknown ordering {other:?} (expected \"cell_first\" or \"rule_first\")"
            )),
        }
    }
}

/// Form-issue kinds recognised for per-kind form weights.
/// Classification is by the issue text the verifier emits.
pub const FORM_ISSUE_KINDS: [&str; 7] = [
    "line_count",
    "cell_count",
    "trailing_period",
    "malformed_cell",
    "colour",
    "symbol",
    "other",
];

/// Classify one verifier form-issue string into a
/// [`FORM_ISSUE_KINDS`] kind.
pub fn form_issue_kind(issue: &str) -> &'static str {
    if issue.contains("trailing period") {
        "trailing_period"
    } else if issue.contains("lines, expected") {
        "line_count"
    } else if issue.contains("cells, expected") || issue.contains("characters, expected") {
        "cell_count"
    } else if issue.contains("malformed cell") {
        "malformed_cell"
    } else if issue.contains("colour") {
        "colour"
    } else if issue.contains("symbol") {
        "symbol"
    } else {
        "other"
    }
}

/// A user-adjustable relative scoring profile. The verdict is
/// never part of a profile: see the module docs.
#[derive(Clone, Debug, PartialEq)]
pub struct ScoringProfile {
    /// Profile name, echoed in score output.
    pub name: String,
    /// Penalty weight per content cell mismatch.
    pub cell_weight: f64,
    /// Default penalty weight per rule violation.
    pub rule_weight: f64,
    /// Per-rule-kind penalty weights, overriding `rule_weight`.
    pub rule_kind_weights: BTreeMap<String, f64>,
    /// Default penalty weight per form issue.
    pub form_weight: f64,
    /// Per-form-kind penalty weights, overriding `form_weight`.
    pub form_kind_weights: BTreeMap<String, f64>,
    /// Penalty weight for a semantically wrong answer.
    pub semantic_weight: f64,
    /// Whether form issues count in penalty and ordering at all.
    pub count_form: bool,
    /// Closeness ordering after the verdict.
    pub ordering: Ordering,
    /// Normalise violation counts by their totals (rates) before
    /// weighting; off means raw counts.
    pub normalize: bool,
}

impl Default for ScoringProfile {
    /// The historical engine behaviour: relative score = content
    /// score, cell-first ordering, form counted in ordering.
    fn default() -> Self {
        ScoringProfile {
            name: "default".into(),
            cell_weight: 1.0,
            rule_weight: 0.0,
            rule_kind_weights: BTreeMap::new(),
            form_weight: 0.0,
            form_kind_weights: BTreeMap::new(),
            semantic_weight: 0.0,
            count_form: true,
            ordering: Ordering::CellFirst,
            normalize: true,
        }
    }
}

// `pub(crate)` so the Kani harnesses (src/kani_proofs.rs) can
// stub this one function: its error messages format the `f64`
// weight, and CBMC unwinding float formatting (Grisu) makes the
// scoring harnesses intractable even though that branch is
// unreachable for valid weights. The stub keeps the exact
// Ok/Err logic and drops only the formatted value.
pub(crate) fn check_weight(label: &str, w: f64) -> Result<(), String> {
    if !w.is_finite() {
        return Err(format!("{label} weight must be finite, got {w}"));
    }
    if w < 0.0 {
        return Err(format!(
            "{label} weight must be non-negative, got {w} \
             (negative weights break monotonicity)"
        ));
    }
    Ok(())
}

impl ScoringProfile {
    /// Validate the profile. Invalid profiles are rejected, never
    /// silently repaired: a disputed measurement must be explicit.
    pub fn validate(&self) -> Result<(), String> {
        if self.name.trim().is_empty() {
            return Err("profile name must be non-empty".into());
        }
        check_weight("cell", self.cell_weight)?;
        check_weight("rule", self.rule_weight)?;
        check_weight("form", self.form_weight)?;
        check_weight("semantic", self.semantic_weight)?;
        for (kind, w) in &self.rule_kind_weights {
            if !RULE_KINDS.contains(&kind.as_str()) {
                return Err(format!(
                    "unknown rule kind {kind:?} in rule_kind_weights \
                     (known: {})",
                    RULE_KINDS.join(", ")
                ));
            }
            check_weight(&format!("rule kind {kind}"), *w)?;
        }
        for (kind, w) in &self.form_kind_weights {
            if !FORM_ISSUE_KINDS.contains(&kind.as_str()) {
                return Err(format!(
                    "unknown form issue kind {kind:?} in form_kind_weights \
                     (known: {})",
                    FORM_ISSUE_KINDS.join(", ")
                ));
            }
            check_weight(&format!("form kind {kind}"), *w)?;
        }
        Ok(())
    }

    /// Headline guard (red/blue cycle 2, 2026-12-25): a profile
    /// may headline relative scores only if a fully-wrong answer
    /// cannot score ~1. Requires `validate()` plus: every
    /// weight in [0, 1e6]; full-mismatch cell penalty >= 1
    /// (normalize: `cell_weight >= 1`; raw:
    /// `cell_weight * cells_total >= 1`); no inert weights
    /// (form weights with `count_form=false`); semantic weight
    /// only when `semantic_correct` is verifier-derived, never
    /// caller-supplied. Kind-only / form-only / semantic-only
    /// profiles are diagnostic by construction: label them and
    /// never compare them with headline relative scores.
    pub fn validate_headline(
        &self,
        cells_total: usize,
        semantic_verifier_derived: bool,
    ) -> Result<(), String> {
        self.validate()?;
        let weights = [
            ("cell", self.cell_weight),
            ("rule", self.rule_weight),
            ("form", self.form_weight),
            ("semantic", self.semantic_weight),
        ];
        for (label, w) in weights {
            if w > 1e6 {
                return Err(format!(
                    "{label} weight {w} exceeds the headline cap 1e6; diagnostic only"
                ));
            }
        }
        for (kind, w) in self.rule_kind_weights.iter().chain(&self.form_kind_weights) {
            if *w > 1e6 {
                return Err(format!(
                    "kind weight {kind}={w} exceeds the headline cap 1e6; diagnostic only"
                ));
            }
        }
        if cells_total == 0 {
            return Err("headline guard needs cells_total >= 1".into());
        }
        let full_mismatch_penalty = if self.normalize {
            self.cell_weight
        } else {
            self.cell_weight * cells_total as f64
        };
        if full_mismatch_penalty < 1.0 {
            return Err(format!(
                "full-mismatch cell penalty {full_mismatch_penalty} < 1: a fully-wrong answer could score ~1 under this profile; diagnostic only, never headline"
            ));
        }
        if !self.count_form
            && (self.form_weight > 0.0 || self.form_kind_weights.values().any(|w| *w > 0.0))
        {
            return Err(
                "inert form weights with count_form=false; diagnostic only, never headline".into(),
            );
        }
        if self.semantic_weight > 0.0 && !semantic_verifier_derived {
            return Err(
                "semantic weight requires verifier-derived semantic_correct, never a caller-supplied value; diagnostic only, never headline"
                    .into(),
            );
        }
        Ok(())
    }

    fn rule_weight_for(&self, kind: &str) -> f64 {
        self.rule_kind_weights
            .get(kind)
            .copied()
            .unwrap_or(self.rule_weight)
    }

    fn form_weight_for(&self, kind: &str) -> f64 {
        self.form_kind_weights
            .get(kind)
            .copied()
            .unwrap_or(self.form_weight)
    }

    /// Parse a profile from JSON. Unknown keys, wrong types,
    /// duplicate keys, unknown rule/form kinds, and negative or
    /// non-finite weights are all rejected. Missing keys take
    /// default-profile values, so `{}` is the default profile.
    ///
    /// ```json
    /// {
    ///   "name": "strict-form",
    ///   "cell_weight": 1.0,
    ///   "rule_weight": 0.5,
    ///   "rule_kind_weights": {"symmetry": 2.0},
    ///   "form_weight": 0.25,
    ///   "form_kind_weights": {"trailing_period": 0.0},
    ///   "semantic_weight": 3.0,
    ///   "count_form": true,
    ///   "ordering": "rule_first",
    ///   "normalize": true
    /// }
    /// ```
    pub fn from_json(text: &str) -> Result<ScoringProfile, String> {
        let value = Json::parse(text)?;
        let pairs = match &value {
            Json::Obj(pairs) => pairs,
            _ => return Err("scoring profile must be a JSON object".into()),
        };
        let mut profile = ScoringProfile::default();
        let mut seen: Vec<&str> = Vec::new();
        for (key, val) in pairs {
            if seen.contains(&key.as_str()) {
                return Err(format!("duplicate profile key {key:?}"));
            }
            seen.push(key.as_str());
            match key.as_str() {
                "name" => {
                    profile.name = val
                        .as_str()
                        .ok_or("profile \"name\" must be a string")?
                        .to_string()
                }
                "cell_weight" => profile.cell_weight = val.as_weight("cell_weight")?,
                "rule_weight" => profile.rule_weight = val.as_weight("rule_weight")?,
                "form_weight" => profile.form_weight = val.as_weight("form_weight")?,
                "semantic_weight" => profile.semantic_weight = val.as_weight("semantic_weight")?,
                "rule_kind_weights" => {
                    profile.rule_kind_weights = val.as_weight_map("rule_kind_weights")?
                }
                "form_kind_weights" => {
                    profile.form_kind_weights = val.as_weight_map("form_kind_weights")?
                }
                "count_form" => {
                    profile.count_form = val
                        .as_bool()
                        .ok_or("profile \"count_form\" must be a boolean")?
                }
                "normalize" => {
                    profile.normalize = val
                        .as_bool()
                        .ok_or("profile \"normalize\" must be a boolean")?
                }
                "ordering" => {
                    profile.ordering = Ordering::parse(
                        val.as_str()
                            .ok_or("profile \"ordering\" must be a string")?,
                    )?
                }
                other => {
                    return Err(format!(
                        "unknown profile key {other:?} (known: name, \
                         cell_weight, rule_weight, rule_kind_weights, \
                         form_weight, form_kind_weights, semantic_weight, \
                         count_form, ordering, normalize)"
                    ))
                }
            }
        }
        profile.validate()?;
        Ok(profile)
    }

    /// Serialise the profile to JSON (round-trips through
    /// [`ScoringProfile::from_json`]).
    pub fn to_json(&self) -> String {
        let map_json = |m: &BTreeMap<String, f64>| -> String {
            let inner: Vec<String> = m
                .iter()
                .map(|(k, v)| format!("{}: {}", json_str(k), json_f64(*v)))
                .collect();
            format!("{{{}}}", inner.join(", "))
        };
        format!(
            "{{\"name\": {}, \"cell_weight\": {}, \"rule_weight\": {}, \
             \"rule_kind_weights\": {}, \"form_weight\": {}, \
             \"form_kind_weights\": {}, \"semantic_weight\": {}, \
             \"count_form\": {}, \"ordering\": {}, \"normalize\": {}}}",
            json_str(&self.name),
            json_f64(self.cell_weight),
            json_f64(self.rule_weight),
            map_json(&self.rule_kind_weights),
            json_f64(self.form_weight),
            map_json(&self.form_kind_weights),
            json_f64(self.semantic_weight),
            self.count_form,
            json_str(self.ordering.as_str()),
            self.normalize
        )
    }
}

/// The violation counts of one reply, the input to the relative
/// layer. Denominators are fixed per task so normalised penalties
/// stay monotone in the counts.
///
/// The fields are redundant by design (per-kind maps beside
/// totals, matching beside mismatches), so they must agree:
/// see [`Violations::validate`]. Verifier-produced counts
/// ([`Violations::from_write_result`] on a verifier result)
/// always do; hand-built contradictory counts are rejected at
/// scoring time and are never the exact ideal.
#[derive(Clone, Debug, PartialEq)]
pub struct Violations {
    /// Content cells differing from the ideal (after form
    /// normalisation, as in content diagnostics).
    pub cell_mismatches: usize,
    /// Total content cells.
    pub cells_total: usize,
    /// Content cells matching (for ordering).
    pub content_cells_matching: usize,
    /// Rule violations per rule kind.
    pub rule_violations: BTreeMap<String, usize>,
    /// Total rules.
    pub rules_total: usize,
    /// Contentful rules satisfied (for ordering).
    pub contentful_rules_satisfied: usize,
    /// Form issues per form-issue kind.
    pub form_violations: BTreeMap<String, usize>,
    /// Total form issues.
    pub form_issue_count: usize,
    /// Normalisation denominator for form issues (task height /
    /// answer lines, fixed per task; at least 1).
    pub form_denominator: usize,
    /// `Some(true)` semantically correct answer, `Some(false)`
    /// semantically wrong, `None` not a semantic task / unknown.
    pub semantic_correct: Option<bool>,
}

impl Violations {
    /// Extract violations from a verifier result.
    /// `form_denominator` should be `max(task height, answer
    /// lines)`; pass at least 1.
    pub fn from_write_result(
        result: &WriteResult,
        semantic_correct: Option<bool>,
        form_denominator: usize,
    ) -> Violations {
        let mut rule_violations: BTreeMap<String, usize> = BTreeMap::new();
        for rr in &result.rule_results {
            if !rr.satisfied {
                *rule_violations.entry(rr.rule_kind.clone()).or_insert(0) += 1;
            }
        }
        let mut form_violations: BTreeMap<String, usize> = BTreeMap::new();
        for issue in &result.form_issues {
            *form_violations
                .entry(form_issue_kind(issue).to_string())
                .or_insert(0) += 1;
        }
        Violations {
            cell_mismatches: result
                .content_cells_total
                .saturating_sub(result.content_cells_matching),
            cells_total: result.content_cells_total,
            content_cells_matching: result.content_cells_matching,
            rule_violations,
            rules_total: result.rules_total,
            contentful_rules_satisfied: result.contentful_rules_satisfied,
            form_violations,
            // Never let a stale/hand-built count hide listed
            // issues: a result carrying issues with count 0
            // would otherwise read as form-clean. The max keeps
            // the listed issues visible; if the supplied count
            // exceeds the listed issues, the map and the count
            // disagree and `validate` rejects at scoring time
            // instead of silently trusting either. Verifier-
            // produced results always agree exactly.
            form_issue_count: result.form_issue_count.max(result.form_issues.len()),
            form_denominator: form_denominator.max(1),
            semantic_correct,
        }
    }

    /// Validate internal consistency. Contradictory counts are
    /// rejected, never silently repaired (the same style as
    /// [`ScoringProfile::validate`]): a disputed measurement
    /// must be explicit, and no contradiction may read as the
    /// exact ideal or take the full relative grade.
    ///
    /// The definitional relations a verifier result satisfies:
    ///
    /// * `content_cells_matching + cell_mismatches == cells_total`
    /// * the form map sums to `form_issue_count` (both
    ///   directions: a map hiding behind a zero count, and a
    ///   count with no per-kind breakdown, are contradictions)
    /// * rule violations plus contentful rules satisfied do
    ///   not exceed `rules_total` (a violated rule is not a
    ///   satisfied contentful rule; both are subsets of the
    ///   task's rules, so this also bounds each part alone)
    /// * only known rule/form kinds appear in the maps
    /// * `form_denominator >= 1`
    pub fn validate(&self) -> Result<(), String> {
        let checked_sum =
            |label: &str, values: &BTreeMap<String, usize>| -> Result<usize, String> {
                values.values().try_fold(0usize, |acc, &n| {
                    acc.checked_add(n)
                        .ok_or_else(|| format!("inconsistent violations: {label} counts overflow"))
                })
            };
        for kind in self.rule_violations.keys() {
            if !RULE_KINDS.contains(&kind.as_str()) {
                return Err(format!(
                    "inconsistent violations: unknown rule kind {kind:?} \
                     in rule_violations (known: {})",
                    RULE_KINDS.join(", ")
                ));
            }
        }
        for kind in self.form_violations.keys() {
            if !FORM_ISSUE_KINDS.contains(&kind.as_str()) {
                return Err(format!(
                    "inconsistent violations: unknown form issue kind {kind:?} \
                     in form_violations (known: {})",
                    FORM_ISSUE_KINDS.join(", ")
                ));
            }
        }
        match self
            .content_cells_matching
            .checked_add(self.cell_mismatches)
        {
            Some(sum) if sum == self.cells_total => {}
            _ => {
                return Err(format!(
                    "inconsistent violations: content_cells_matching ({}) + \
                     cell_mismatches ({}) != cells_total ({})",
                    self.content_cells_matching, self.cell_mismatches, self.cells_total
                ))
            }
        }
        let form_map_total = checked_sum("form_violations", &self.form_violations)?;
        if form_map_total != self.form_issue_count {
            return Err(format!(
                "inconsistent violations: form_violations sum to \
                 {form_map_total} but form_issue_count is {}",
                self.form_issue_count
            ));
        }
        if self.form_denominator == 0 {
            return Err("inconsistent violations: form_denominator must be at least 1".into());
        }
        let rule_total = checked_sum("rule_violations", &self.rule_violations)?;
        match self.contentful_rules_satisfied.checked_add(rule_total) {
            Some(sum) if sum <= self.rules_total => {}
            _ => {
                return Err(format!(
                    "inconsistent violations: contentful_rules_satisfied ({}) + \
                     rule violations ({rule_total}) exceeds rules_total ({})",
                    self.contentful_rules_satisfied, self.rules_total
                ))
            }
        }
        Ok(())
    }

    /// True iff the reply is the exact proven ideal: internally
    /// consistent counts (see [`Violations::validate`]), no
    /// content mismatch, no rule violation, no form issue in
    /// either the count or the per-kind map, and not
    /// semantically wrong. This is fixed-core territory; no
    /// profile can redefine it, and contradictory counts are
    /// never exact even when every field exactness used to
    /// read happens to be zero.
    pub fn exact_ideal(&self) -> bool {
        // Audit 2026-12-20: all-zero counts over a zero-cell
        // task read as the exact ideal (full relative grade
        // for describing nothing). A real ideal has cells.
        self.validate().is_ok()
            && self.cells_total > 0
            && self.cell_mismatches == 0
            && self.rule_violations.values().all(|&n| n == 0)
            && self.form_issue_count == 0
            && self.form_violations.values().all(|&n| n == 0)
            && self.semantic_correct != Some(false)
    }

    /// Total rule violations across kinds.
    ///
    /// Panics loudly if the per-kind counts sum past
    /// `usize::MAX` (in release builds too, where a plain
    /// `sum()` would wrap to a small count); such counts are
    /// contradictory and [`Violations::validate`] rejects
    /// them, so call that first on untrusted counts.
    pub fn rule_violation_count(&self) -> usize {
        self.try_rule_violation_count()
            .expect("rule_violations counts overflow usize; validate() rejects such counts")
    }

    /// Checked [`Violations::rule_violation_count`]: `None` on
    /// overflow instead of panicking, for untrusted counts.
    pub fn try_rule_violation_count(&self) -> Option<usize> {
        self.rule_violations
            .values()
            .try_fold(0usize, |acc, &n| acc.checked_add(n))
    }

    /// Total form issues across kinds, from the per-kind map.
    /// For consistent counts this equals `form_issue_count`.
    ///
    /// Panics loudly on sum overflow, like
    /// [`Violations::rule_violation_count`].
    pub fn form_violation_count(&self) -> usize {
        self.try_form_violation_count()
            .expect("form_violations counts overflow usize; validate() rejects such counts")
    }

    /// Checked [`Violations::form_violation_count`]: `None` on
    /// overflow instead of panicking, for untrusted counts.
    pub fn try_form_violation_count(&self) -> Option<usize> {
        self.form_violations
            .values()
            .try_fold(0usize, |acc, &n| acc.checked_add(n))
    }
}

/// The result of applying a profile: fixed verdict plus the
/// adjustable relative score.
#[derive(Clone, Debug, PartialEq)]
pub struct ProfileScore {
    /// Profile name used.
    pub profile_name: String,
    /// Fixed-core verdict, passed through unchanged (1.0 or 0.0).
    pub verdict: f64,
    /// True iff the reply is the exact proven ideal.
    pub exact_ideal: bool,
    /// Weighted violation penalty under the profile (>= 0,
    /// capped at `f64::MAX` when finite weights times huge
    /// counts would overflow to `inf`).
    pub penalty: f64,
    /// Relative score in [0, 1]; 1.0 only for the exact ideal.
    pub relative_score: f64,
    /// Ordering key, larger = closer: verdict first (fixed),
    /// then the profile's ordering components.
    pub closeness_key: (f64, i64, i64, i64),
}

impl ProfileScore {
    /// Serialise to JSON. Non-finite fields (only reachable
    /// through a hand-built score / forged verdict argument)
    /// render as `null`, never as bare `NaN`/`inf` tokens
    /// that are not JSON (audit 2026-12-20, same guard as
    /// `WriteResult::to_json`).
    pub fn to_json(&self) -> String {
        let f = json_f64;
        format!(
            "{{\"profile\": {}, \"verdict\": {}, \"exact_ideal\": {}, \
             \"penalty\": {}, \"relative_score\": {}, \
             \"closeness_key\": [{}, {}, {}, {}]}}",
            json_str(&self.profile_name),
            f(self.verdict),
            self.exact_ideal,
            f(self.penalty),
            f(self.relative_score),
            f(self.closeness_key.0),
            self.closeness_key.1,
            self.closeness_key.2,
            self.closeness_key.3
        )
    }
}

/// Cap for any non-exact reply: the full grade is reserved for
/// the exact proven ideal under every profile, even one whose
/// weights are all zero or which does not count form.
pub const NON_IDEAL_CAP: f64 = 1.0 - 1e-9;

/// Apply a profile to a verifier result. The verdict is passed
/// through untouched; only the relative layer is computed.
pub fn score_with_profile(
    result: &WriteResult,
    semantic_correct: Option<bool>,
    form_denominator: usize,
    profile: &ScoringProfile,
) -> Result<ProfileScore, String> {
    let violations = Violations::from_write_result(result, semantic_correct, form_denominator);
    score_violations(result.verdict, &violations, profile)
}

/// Apply a profile to explicit violation counts and a fixed-core
/// verdict. Enforces the invariants: verdict unchanged, exact
/// ideal uniquely maximal at 1.0, monotonicity under valid
/// (non-negative) weights. Internally contradictory violation
/// counts are rejected (see [`Violations::validate`]) rather
/// than scored, so no contradiction can take the full grade.
pub fn score_violations(
    verdict: f64,
    violations: &Violations,
    profile: &ScoringProfile,
) -> Result<ProfileScore, String> {
    profile.validate()?;
    violations.validate()?;
    let rate = |count: usize, total: usize| -> f64 {
        if profile.normalize {
            if total == 0 {
                0.0
            } else {
                count as f64 / total as f64
            }
        } else {
            count as f64
        }
    };
    let mut penalty =
        profile.cell_weight * rate(violations.cell_mismatches, violations.cells_total);
    for (kind, count) in &violations.rule_violations {
        penalty += profile.rule_weight_for(kind) * rate(*count, violations.rules_total);
    }
    if profile.count_form {
        for (kind, count) in &violations.form_violations {
            penalty += profile.form_weight_for(kind) * rate(*count, violations.form_denominator);
        }
    }
    if violations.semantic_correct == Some(false) {
        penalty += profile.semantic_weight;
    }
    // Weights are validated non-negative and counts are counts,
    // so penalty >= 0 by construction; clamp float dust only.
    // A finite huge weight times a huge count can overflow to
    // +inf (never NaN: every term is non-negative); cap at
    // f64::MAX so the penalty stays finite and serialises as
    // valid JSON. The relative score is already 0 there, and
    // the cap is monotone, so no ordering inverts.
    let penalty = if penalty.is_finite() {
        penalty.max(0.0)
    } else {
        f64::MAX
    };
    let exact = violations.exact_ideal();
    let raw = if profile.normalize {
        (1.0 - penalty).clamp(0.0, 1.0)
    } else {
        1.0 / (1.0 + penalty)
    };
    let relative_score = if exact {
        // Penalty is 0 for the exact ideal under every profile.
        1.0
    } else {
        raw.min(NON_IDEAL_CAP)
    };
    // Saturating cast: consistent counts above i64::MAX must
    // not wrap (usize::MAX as i64 == -1 read as the worst
    // matching / best form component, and negating 2^63
    // panicked in debug and wrapped in release). Saturation
    // ties beyond the cap but never inverts the ordering.
    let saturating_i64 = |n: usize| n.min(i64::MAX as usize) as i64;
    let form_component = if profile.count_form {
        -saturating_i64(violations.form_issue_count)
    } else {
        0
    };
    let closeness_key = match profile.ordering {
        Ordering::CellFirst => (
            verdict,
            saturating_i64(violations.content_cells_matching),
            saturating_i64(violations.contentful_rules_satisfied),
            form_component,
        ),
        Ordering::RuleFirst => (
            verdict,
            saturating_i64(violations.contentful_rules_satisfied),
            saturating_i64(violations.content_cells_matching),
            form_component,
        ),
    };
    Ok(ProfileScore {
        profile_name: profile.name.clone(),
        verdict,
        exact_ideal: exact,
        penalty,
        relative_score,
        closeness_key,
    })
}

// ---------------------------------------------------------------------------
// Minimal JSON parser for profile documents (std only, as elsewhere)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
// Full JSON value model for profile documents; not every
// variant's payload is read (arrays are parsed only so unknown
// keys carrying them get the proper unknown-key error).
#[allow(dead_code)]
enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    fn as_bool(&self) -> Option<bool> {
        match self {
            Json::Bool(b) => Some(*b),
            _ => None,
        }
    }

    fn as_weight(&self, label: &str) -> Result<f64, String> {
        match self {
            Json::Num(n) => Ok(*n),
            _ => Err(format!("profile {label:?} must be a number")),
        }
    }

    fn as_weight_map(&self, label: &str) -> Result<BTreeMap<String, f64>, String> {
        match self {
            Json::Obj(pairs) => {
                let mut map = BTreeMap::new();
                for (kind, val) in pairs {
                    if map.contains_key(kind) {
                        return Err(format!("duplicate key {kind:?} in {label}"));
                    }
                    map.insert(kind.clone(), val.as_weight(label)?);
                }
                Ok(map)
            }
            _ => Err(format!("profile {label:?} must be an object of numbers")),
        }
    }

    fn parse(text: &str) -> Result<Json, String> {
        let chars: Vec<char> = text.chars().collect();
        let mut pos = 0usize;
        let value = Self::parse_value(&chars, &mut pos, 0)?;
        Self::skip_ws(&chars, &mut pos);
        if pos != chars.len() {
            return Err(format!("trailing characters at {pos} in profile JSON"));
        }
        Ok(value)
    }

    fn skip_ws(chars: &[char], pos: &mut usize) {
        while *pos < chars.len() && chars[*pos].is_whitespace() {
            *pos += 1;
        }
    }

    fn parse_value(chars: &[char], pos: &mut usize, depth: usize) -> Result<Json, String> {
        // Bounded recursion: a profile document nests at most a
        // few levels (object -> weight map -> number); anything
        // deeper is rejected instead of overflowing the stack
        // on adversarial input such as 100k opening brackets
        // (found by the proptest parser-robustness suite).
        const MAX_DEPTH: usize = 128;
        if depth > MAX_DEPTH {
            return Err(format!(
                "profile JSON nested deeper than {MAX_DEPTH} levels"
            ));
        }
        Self::skip_ws(chars, pos);
        match chars.get(*pos) {
            Some('{') => {
                *pos += 1;
                let mut pairs = Vec::new();
                Self::skip_ws(chars, pos);
                if chars.get(*pos) == Some(&'}') {
                    *pos += 1;
                    return Ok(Json::Obj(pairs));
                }
                loop {
                    let key = match Self::parse_value(chars, pos, depth + 1)? {
                        Json::Str(s) => s,
                        _ => return Err("object key must be a string".into()),
                    };
                    Self::skip_ws(chars, pos);
                    if chars.get(*pos) != Some(&':') {
                        return Err("expected ':' in profile object".into());
                    }
                    *pos += 1;
                    let value = Self::parse_value(chars, pos, depth + 1)?;
                    pairs.push((key, value));
                    Self::skip_ws(chars, pos);
                    match chars.get(*pos) {
                        Some(',') => *pos += 1,
                        Some('}') => {
                            *pos += 1;
                            return Ok(Json::Obj(pairs));
                        }
                        _ => return Err("expected ',' or '}' in profile object".into()),
                    }
                }
            }
            Some('[') => {
                *pos += 1;
                let mut items = Vec::new();
                Self::skip_ws(chars, pos);
                if chars.get(*pos) == Some(&']') {
                    *pos += 1;
                    return Ok(Json::Arr(items));
                }
                loop {
                    items.push(Self::parse_value(chars, pos, depth + 1)?);
                    Self::skip_ws(chars, pos);
                    match chars.get(*pos) {
                        Some(',') => *pos += 1,
                        Some(']') => {
                            *pos += 1;
                            return Ok(Json::Arr(items));
                        }
                        _ => return Err("expected ',' or ']' in profile array".into()),
                    }
                }
            }
            Some('"') => Ok(Json::Str(Self::parse_string(chars, pos)?)),
            Some('t') => Self::parse_literal(chars, pos, "true", Json::Bool(true)),
            Some('f') => Self::parse_literal(chars, pos, "false", Json::Bool(false)),
            Some('n') => Self::parse_literal(chars, pos, "null", Json::Null),
            Some(c) if *c == '-' || c.is_ascii_digit() => {
                let start = *pos;
                while *pos < chars.len()
                    && (chars[*pos].is_ascii_digit()
                        || matches!(chars[*pos], '-' | '+' | '.' | 'e' | 'E'))
                {
                    *pos += 1;
                }
                let text: String = chars[start..*pos].iter().collect();
                text.parse::<f64>()
                    .map(Json::Num)
                    .map_err(|_| format!("bad number {text:?} in profile JSON"))
            }
            _ => Err(format!("unexpected character at {pos} in profile JSON")),
        }
    }

    fn parse_literal(
        chars: &[char],
        pos: &mut usize,
        literal: &str,
        value: Json,
    ) -> Result<Json, String> {
        let lit: Vec<char> = literal.chars().collect();
        if chars.len() >= *pos + lit.len() && chars[*pos..*pos + lit.len()] == lit[..] {
            *pos += lit.len();
            Ok(value)
        } else {
            Err(format!("bad literal at {pos} in profile JSON"))
        }
    }

    fn parse_string(chars: &[char], pos: &mut usize) -> Result<String, String> {
        *pos += 1; // opening quote
        let mut out = String::new();
        loop {
            match chars.get(*pos) {
                None => return Err("unterminated string in profile JSON".into()),
                Some('"') => {
                    *pos += 1;
                    return Ok(out);
                }
                Some('\\') => {
                    *pos += 1;
                    match chars.get(*pos) {
                        Some('"') => out.push('"'),
                        Some('\\') => out.push('\\'),
                        Some('/') => out.push('/'),
                        Some('b') => out.push('\u{8}'),
                        Some('f') => out.push('\u{c}'),
                        Some('n') => out.push('\n'),
                        Some('r') => out.push('\r'),
                        Some('t') => out.push('\t'),
                        Some('u') => {
                            let hex: String = chars
                                .get(*pos + 1..*pos + 5)
                                .unwrap_or(&[])
                                .iter()
                                .collect();
                            let code = u32::from_str_radix(&hex, 16)
                                .map_err(|_| "bad \\u escape in profile JSON".to_string())?;
                            *pos += 4;
                            out.push(char::from_u32(code).unwrap_or('\u{FFFD}'));
                        }
                        _ => return Err("bad escape in profile JSON string".into()),
                    }
                    *pos += 1;
                }
                Some(c) => {
                    out.push(*c);
                    *pos += 1;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::verify_answer;
    use engine_core::blocks::{Block, Drawing};
    use engine_core::program::{Rule, Task};

    fn task() -> Task {
        let ideal = Drawing::from_cells(
            3,
            2,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(2, 0, "red", "*"),
                Block::new(1, 1, "blue", "#"),
            ],
        );
        let mut t = Task::new(
            "t1",
            7,
            3,
            2,
            "irregular",
            "constrained",
            vec!["*".into(), "#".into()],
            vec!["red".into(), "blue".into()],
            vec![
                Rule::from_pairs(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "2"),
                        ("op", "=="),
                    ],
                ),
                Rule::from_pairs("symmetry", &[("axis", "vertical")]),
            ],
            ideal,
        );
        t.unique = true;
        t
    }

    const IDEAL: &str = "red=*,.,red=*\n.,blue=#,.";
    const WRONG: &str = "red=*,.,.\n.,blue=#,.";
    const SLIPPED: &str = "red=*,.,red=*.\n.,blue=#,.";

    #[test]
    fn default_profile_is_historical_behaviour() {
        let t = task();
        let profile = ScoringProfile::default();
        for answer in [IDEAL, WRONG, SLIPPED, "", "garbage"] {
            let result = verify_answer(&t, answer, "word");
            let scored = score_with_profile(&result, None, 2, &profile).unwrap();
            // Verdict untouched; ordering key identical to the
            // historical closeness_key; relative = content score
            // (capped below 1 for non-exact replies).
            assert_eq!(scored.verdict, result.verdict);
            assert_eq!(scored.closeness_key, result.closeness_key());
            if scored.exact_ideal {
                assert_eq!(scored.relative_score, 1.0);
                assert_eq!(result.content_score, 1.0);
            } else {
                assert_eq!(
                    scored.relative_score,
                    result.content_score.min(NON_IDEAL_CAP)
                );
                assert!(scored.relative_score < 1.0);
            }
        }
        // {} parses to the default profile; JSON round-trips.
        assert_eq!(ScoringProfile::from_json("{}").unwrap(), profile);
        assert_eq!(
            ScoringProfile::from_json(&profile.to_json()).unwrap(),
            profile
        );
    }

    #[test]
    fn non_ideal_never_exact_ideal_or_full_grade() {
        // Regression: a drawing larger than the ideal with
        // unknown extra ink outside the ideal rectangle, rules
        // satisfied, unique task. It previously produced
        // content 6/6 and form_issue_count 0, so the scoring
        // layer read exact-ideal and gave relative 1.0 at
        // verdict 0.
        let mut t = task();
        t.rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "2"),
                ("op", "=="),
            ],
        )];
        let bigger = Drawing::from_cells(
            4,
            2,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(2, 0, "red", "*"),
                Block::new(1, 1, "blue", "#"),
                Block::new(3, 0, "blue", "€"),
                Block::new(3, 1, "blue", "€"),
            ],
        );
        let result = crate::verify::verify_drawing(&t, &bigger);
        assert_eq!(result.verdict, 0.0);
        let scored = score_with_profile(&result, None, 2, &ScoringProfile::default()).unwrap();
        assert!(!scored.exact_ideal);
        assert!(scored.relative_score < 1.0);
        assert!(scored.penalty > 0.0);
        // A stale/hand-built count must not hide listed issues.
        let mut stale = result.clone();
        stale.form_issue_count = 0;
        assert!(!stale.form_issues.is_empty());
        let violations = Violations::from_write_result(&stale, None, 2);
        assert_eq!(violations.form_issue_count, stale.form_issues.len());
        // Unknown ink inside the grid costs content penalty.
        let unknown = verify_answer(&task(), "red=*,red=€,red=*\n.,blue=#,.", "word");
        let scored = score_with_profile(&unknown, None, 2, &ScoringProfile::default()).unwrap();
        assert_eq!(scored.verdict, 0.0);
        assert!(!scored.exact_ideal);
        assert!((scored.penalty - 1.0 / 6.0).abs() < 1e-12);
    }

    #[test]
    fn custom_profile_changes_relative_not_verdict() {
        let t = task();
        let strict = ScoringProfile::from_json(
            r#"{"name":"strict","cell_weight":1,"rule_weight":1,
                "form_weight":1,"semantic_weight":2,
                "ordering":"rule_first"}"#,
        )
        .unwrap();
        let wrong = verify_answer(&t, WRONG, "word");
        let default_score =
            score_with_profile(&wrong, None, 2, &ScoringProfile::default()).unwrap();
        let strict_score = score_with_profile(&wrong, Some(false), 2, &strict).unwrap();
        assert_eq!(strict_score.verdict, 0.0);
        assert_eq!(default_score.verdict, 0.0);
        assert!(strict_score.penalty > default_score.penalty);
        assert!(strict_score.relative_score < default_score.relative_score);
        // Rule-first ordering swaps the middle components.
        assert_eq!(
            strict_score.closeness_key.1,
            wrong.contentful_rules_satisfied as i64
        );
        assert_eq!(
            strict_score.closeness_key.2,
            wrong.content_cells_matching as i64
        );
        // Exact ideal still full grade under the strict profile.
        let ideal = verify_answer(&t, IDEAL, "word");
        let ideal_score = score_with_profile(&ideal, Some(true), 2, &strict).unwrap();
        assert_eq!(ideal_score.verdict, 1.0);
        assert_eq!(ideal_score.relative_score, 1.0);
        assert_eq!(ideal_score.penalty, 0.0);
    }

    #[test]
    fn zero_weights_and_no_form_still_cannot_pass_non_ideal() {
        let t = task();
        let lax = ScoringProfile::from_json(
            r#"{"name":"lax","cell_weight":0,"rule_weight":0,
                "form_weight":0,"semantic_weight":0,"count_form":false}"#,
        )
        .unwrap();
        for answer in [WRONG, SLIPPED, ""] {
            let result = verify_answer(&t, answer, "word");
            let scored = score_with_profile(&result, Some(false), 2, &lax).unwrap();
            assert_eq!(scored.verdict, 0.0, "{answer:?}");
            assert!(scored.relative_score < 1.0, "{answer:?}");
            assert_eq!(scored.closeness_key.3, 0); // form not counted
        }
        // Form-only flaw with form uncounted: relative layer may
        // tie near the top, verdict still 0 (fixed core).
        let slipped = verify_answer(&t, "R*..R*.\n..B#..", "symbol");
        assert_eq!(slipped.form_issue_count, 1);
        assert_eq!(form_issue_kind(&slipped.form_issues[0]), "trailing_period");
        let scored = score_with_profile(&slipped, None, 2, &lax).unwrap();
        assert_eq!(scored.verdict, 0.0);
        assert!(!scored.exact_ideal);
    }

    #[test]
    fn invalid_profiles_rejected() {
        for bad in [
            r#"{"cell_weight":-1}"#,
            r#"{"rule_kind_weights":{"symmetry":-0.5}}"#,
            r#"{"rule_kind_weights":{"nonsense":1}}"#,
            r#"{"form_kind_weights":{"nonsense":1}}"#,
            r#"{"unknown_key":1}"#,
            r#"{"ordering":"sideways"}"#,
            r#"{"count_form":"yes"}"#,
            r#"{"cell_weight":"heavy"}"#,
            r#"{"cell_weight":1,"cell_weight":2}"#,
            r#"{"name":""}"#,
            "not json",
            "[1,2]",
        ] {
            assert!(ScoringProfile::from_json(bad).is_err(), "{bad}");
        }
        // Programmatic construction is validated at scoring time.
        let p = ScoringProfile {
            cell_weight: f64::NAN,
            ..ScoringProfile::default()
        };
        assert!(p.validate().is_err());
        let p = ScoringProfile {
            cell_weight: f64::INFINITY,
            ..ScoringProfile::default()
        };
        assert!(p.validate().is_err());
    }

    #[test]
    fn per_kind_weights_and_normalization() {
        let t = task();
        // WRONG breaks count + symmetry; weighting symmetry only
        // must cost more than weighting count only at same weight
        // when... both are 1 of 2 rules, so use different weights.
        let sym_heavy =
            ScoringProfile::from_json(r#"{"rule_weight":0,"rule_kind_weights":{"symmetry":4}}"#)
                .unwrap();
        let wrong = verify_answer(&t, WRONG, "word");
        let scored = score_with_profile(&wrong, None, 2, &sym_heavy).unwrap();
        // cell 1/6 + symmetry 4 * 1/2 = 2.166.., clamped score 0.
        assert!((scored.penalty - (1.0 / 6.0 + 2.0)).abs() < 1e-12);
        assert_eq!(scored.relative_score, 0.0);
        // Unnormalised: raw counts, score 1/(1+penalty).
        let raw = ScoringProfile::from_json(r#"{"cell_weight":1,"normalize":false}"#).unwrap();
        let scored = score_with_profile(&wrong, None, 2, &raw).unwrap();
        assert_eq!(scored.penalty, 1.0); // one mismatched cell
        assert_eq!(scored.relative_score, 0.5);
        // Form kinds: trailing period can be forgiven relatively.
        let forgive = ScoringProfile::from_json(
            r#"{"form_weight":1,"form_kind_weights":{"trailing_period":0}}"#,
        )
        .unwrap();
        let slipped = verify_answer(&t, "R*..R*.\n..B#..", "symbol");
        assert_eq!(slipped.form_issue_count, 1);
        assert_eq!(form_issue_kind(&slipped.form_issues[0]), "trailing_period");
        let scored = score_with_profile(&slipped, None, 2, &forgive).unwrap();
        assert_eq!(scored.penalty, 0.0);
        assert_eq!(scored.verdict, 0.0); // fixed core unmoved
        assert!(scored.relative_score < 1.0);
    }

    fn consistent_ideal() -> Violations {
        Violations {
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
        }
    }

    #[test]
    fn zero_cell_counts_never_exact_and_json_is_finite() {
        // Audit 2026-12-20: all-zero counts over zero cells
        // read as exact ideal / full grade; a forged NaN
        // verdict serialised as a bare NaN token.
        let mut v = consistent_ideal();
        v.cells_total = 0;
        v.content_cells_matching = 0;
        assert!(v.validate().is_ok());
        assert!(!v.exact_ideal());
        let scored = score_violations(0.0, &v, &ScoringProfile::default()).unwrap();
        assert!(!scored.exact_ideal);
        assert!(scored.relative_score < 1.0);
        let forged = ProfileScore {
            profile_name: "x".into(),
            verdict: f64::NAN,
            exact_ideal: false,
            penalty: f64::INFINITY,
            relative_score: f64::NAN,
            closeness_key: (f64::NAN, 0, 0, 0),
        };
        let json = forged.to_json();
        assert!(!json.contains("NaN") && !json.contains("inf"), "{json}");
        assert!(json.contains("\"verdict\": null"), "{json}");
    }

    #[test]
    fn contradictory_form_map_never_exact_or_perfect() {
        // Audit 2026-12-20 forgery case: form map has 2 errors,
        // form_issue_count is 0. Before the fix this scored
        // exact=true, penalty=2, relative=1 simultaneously,
        // because exact_ideal read the count only.
        let mut v = consistent_ideal();
        v.form_violations.insert("other".into(), 2);
        assert_eq!(v.form_violation_count(), 2);
        assert_eq!(v.form_issue_count, 0);
        assert!(!v.exact_ideal());
        let err = v.validate().unwrap_err();
        assert!(err.contains("form_violations sum to 2"), "{err}");
        let profile = ScoringProfile::from_json(r#"{"form_weight":1,"normalize":false}"#).unwrap();
        let err = score_violations(1.0, &v, &profile).unwrap_err();
        assert!(err.contains("inconsistent violations"), "{err}");
    }

    #[test]
    fn contradictory_violations_rejected_not_perfect() {
        // Every definitional contradiction: never exact, and
        // scoring rejects loudly instead of repairing silently.
        let mut cases: Vec<(&str, Violations)> = Vec::new();
        let mut v = consistent_ideal();
        v.form_violations.insert("other".into(), 2);
        v.form_issue_count = 1;
        cases.push(("form map 2, count 1", v));
        let mut v = consistent_ideal();
        v.form_issue_count = 2;
        cases.push(("form map 0, count 2", v));
        let mut v = consistent_ideal();
        v.content_cells_matching = 5;
        cases.push(("mismatches 0, matching 5 of 6", v));
        let mut v = consistent_ideal();
        v.content_cells_matching = 7;
        cases.push(("mismatches 0, matching 7 of 6", v));
        let mut v = consistent_ideal();
        v.cell_mismatches = 1;
        cases.push(("mismatches 1, matching 6 of 6", v));
        let mut v = consistent_ideal();
        v.contentful_rules_satisfied = 3;
        cases.push(("contentful 3 of 2 rules", v));
        let mut v = consistent_ideal();
        v.rule_violations.insert("symmetry".into(), 3);
        v.contentful_rules_satisfied = 0;
        cases.push(("rule violations 3 of 2 rules", v));
        let mut v = consistent_ideal();
        v.rule_violations.insert("symmetry".into(), 1);
        cases.push(("contentful 2 plus 1 violation of 2 rules", v));
        let mut v = consistent_ideal();
        v.form_violations.insert("bogus_form".into(), 1);
        v.form_issue_count = 1;
        cases.push(("unknown form kind", v));
        let mut v = consistent_ideal();
        v.rule_violations.insert("bogus_rule".into(), 1);
        v.contentful_rules_satisfied = 1;
        cases.push(("unknown rule kind", v));
        let mut v = consistent_ideal();
        v.form_violations.insert("other".into(), 1);
        v.form_issue_count = 1;
        v.form_denominator = 0;
        cases.push(("form denominator 0", v));
        assert_eq!(cases.len(), 11);
        let profile = ScoringProfile::default();
        for (name, v) in &cases {
            assert!(!v.exact_ideal(), "{name}");
            assert!(v.validate().is_err(), "{name}");
            assert!(score_violations(1.0, v, &profile).is_err(), "{name}");
        }
        // Consistent inputs are untouched: the exact ideal is
        // still exact and full grade, zero-valued known-kind
        // entries included, and a consistent non-ideal scores.
        let mut ideal = consistent_ideal();
        ideal.rule_violations.insert("symmetry".into(), 0);
        ideal.form_violations.insert("other".into(), 0);
        assert!(ideal.validate().is_ok());
        assert!(ideal.exact_ideal());
        let scored = score_violations(1.0, &ideal, &profile).unwrap();
        assert!(scored.exact_ideal);
        assert_eq!(scored.penalty, 0.0);
        assert_eq!(scored.relative_score, 1.0);
        let mut non_ideal = consistent_ideal();
        non_ideal.cell_mismatches = 1;
        non_ideal.content_cells_matching = 5;
        let scored = score_violations(0.0, &non_ideal, &profile).unwrap();
        assert!(!scored.exact_ideal);
        assert!(scored.relative_score < 1.0);
    }

    #[test]
    fn stale_write_result_counts_surface_at_scoring() {
        // Count above the listed issues: map and count disagree
        // after extraction, so scoring rejects instead of
        // trusting the larger count silently.
        let t = task();
        let mut inflated = verify_answer(&t, IDEAL, "word");
        inflated.form_issue_count = 2;
        assert!(inflated.form_issues.is_empty());
        let err = score_with_profile(&inflated, None, 2, &ScoringProfile::default()).unwrap_err();
        assert!(err.contains("form_violations sum to 0"), "{err}");
        // Count below the listed issues is normalised up to the
        // listed issues (never hidden) and scores non-exact.
        let mut stale = verify_answer(&t, SLIPPED, "word");
        assert!(!stale.form_issues.is_empty());
        stale.form_issue_count = 0;
        let scored = score_with_profile(&stale, None, 2, &ScoringProfile::default()).unwrap();
        assert!(!scored.exact_ideal);
        assert!(scored.relative_score < 1.0);
    }

    /// Deterministic xorshift for fuzz-style invariant tests.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
        fn weight(&mut self) -> f64 {
            // 0.0 ..= 3.0 in quarter steps, includes zero.
            self.below(13) as f64 / 4.0
        }
    }

    fn random_violations(rng: &mut Rng) -> Violations {
        // Consistent counts only (the validate contract):
        // matching + mismatches == total, form map sums to the
        // form count, and contentful + rule violations stay
        // within rules_total even after the one-step worsening
        // below (rule sum <= 22, contentful <= 11, +1 worsening
        // <= 34). Mismatches stay below the total so the cell
        // worsening also stays consistent.
        let cells_total = 1 + rng.below(50) as usize;
        let mismatches = rng.below(cells_total as u64) as usize;
        let mut rule_violations = BTreeMap::new();
        for kind in RULE_KINDS {
            let n = rng.below(3) as usize;
            if n > 0 {
                rule_violations.insert(kind.to_string(), n);
            }
        }
        let mut form_violations = BTreeMap::new();
        let mut form_issue_count = 0;
        for kind in FORM_ISSUE_KINDS {
            let n = rng.below(3) as usize;
            if n > 0 {
                form_violations.insert(kind.to_string(), n);
                form_issue_count += n;
            }
        }
        Violations {
            cell_mismatches: mismatches,
            cells_total,
            content_cells_matching: cells_total - mismatches,
            rule_violations,
            rules_total: 34,
            contentful_rules_satisfied: rng.below(12) as usize,
            form_violations,
            form_issue_count,
            form_denominator: 10,
            semantic_correct: match rng.below(3) {
                0 => None,
                1 => Some(true),
                _ => Some(false),
            },
        }
    }

    fn random_profile(rng: &mut Rng) -> ScoringProfile {
        let mut p = ScoringProfile {
            name: "fuzz".into(),
            cell_weight: rng.weight(),
            rule_weight: rng.weight(),
            rule_kind_weights: BTreeMap::new(),
            form_weight: rng.weight(),
            form_kind_weights: BTreeMap::new(),
            semantic_weight: rng.weight(),
            count_form: rng.below(2) == 0,
            ordering: if rng.below(2) == 0 {
                Ordering::CellFirst
            } else {
                Ordering::RuleFirst
            },
            normalize: rng.below(2) == 0,
        };
        for kind in RULE_KINDS {
            if rng.below(3) == 0 {
                p.rule_kind_weights.insert(kind.into(), rng.weight());
            }
        }
        for kind in FORM_ISSUE_KINDS {
            if rng.below(3) == 0 {
                p.form_kind_weights.insert(kind.into(), rng.weight());
            }
        }
        p
    }

    #[test]
    fn fuzz_verdict_invariant_and_monotonicity() {
        let mut rng = Rng(0x5eed_2026_1218);
        for _ in 0..4000 {
            let profile = random_profile(&mut rng);
            let base = random_violations(&mut rng);
            // Verdict is fixed-core: exact ideal <=> verdict 1 in
            // this model; profile never changes it.
            let verdict = if base.exact_ideal() { 1.0 } else { 0.0 };
            let scored = score_violations(verdict, &base, &profile).unwrap();
            assert_eq!(scored.verdict, verdict);
            assert!((0.0..=1.0).contains(&scored.relative_score));
            if base.exact_ideal() {
                assert_eq!(scored.relative_score, 1.0);
                assert_eq!(scored.penalty, 0.0);
            } else {
                assert!(scored.relative_score < 1.0);
            }
            // Worsen one component at a time: score never rises,
            // penalty never falls.
            let mut worse = base.clone();
            match rng.below(4) {
                0 => {
                    worse.cell_mismatches += 1;
                    worse.content_cells_matching = worse.content_cells_matching.saturating_sub(1);
                }
                1 => {
                    *worse.rule_violations.entry("symmetry".into()).or_insert(0) += 1;
                }
                2 => {
                    *worse.form_violations.entry("other".into()).or_insert(0) += 1;
                    worse.form_issue_count += 1;
                }
                _ => worse.semantic_correct = Some(false),
            }
            let worse_verdict = if worse.exact_ideal() { 1.0 } else { 0.0 };
            let worse_scored = score_violations(worse_verdict, &worse, &profile).unwrap();
            assert_eq!(worse_scored.verdict, worse_verdict);
            assert!(
                worse_scored.penalty >= scored.penalty,
                "penalty fell: {} -> {}",
                scored.penalty,
                worse_scored.penalty
            );
            assert!(
                worse_scored.relative_score <= scored.relative_score,
                "score rose with more violations: {} -> {}",
                scored.relative_score,
                worse_scored.relative_score
            );
        }
    }

    #[test]
    fn profile_choice_can_flip_relative_ranking() {
        // The legitimate dispute space: two imperfect replies,
        // two valid profiles, opposite relative order, same
        // verdicts (both 0). Mirrors the Lean witness.
        let mut a = Violations {
            cell_mismatches: 1,
            cells_total: 10,
            content_cells_matching: 9,
            rule_violations: BTreeMap::new(),
            rules_total: 2,
            contentful_rules_satisfied: 2,
            form_violations: BTreeMap::new(),
            form_issue_count: 0,
            form_denominator: 10,
            semantic_correct: None,
        };
        let mut b = a.clone();
        b.cell_mismatches = 0;
        b.content_cells_matching = 10;
        b.rule_violations.insert("symmetry".into(), 1);
        b.contentful_rules_satisfied = 1;
        a.rule_violations.clear();
        let cell_heavy =
            ScoringProfile::from_json(r#"{"cell_weight":10,"rule_weight":0}"#).unwrap();
        let rule_heavy =
            ScoringProfile::from_json(r#"{"cell_weight":0,"rule_weight":10}"#).unwrap();
        let a1 = score_violations(0.0, &a, &cell_heavy).unwrap();
        let b1 = score_violations(0.0, &b, &cell_heavy).unwrap();
        let a2 = score_violations(0.0, &a, &rule_heavy).unwrap();
        let b2 = score_violations(0.0, &b, &rule_heavy).unwrap();
        assert!(b1.relative_score > a1.relative_score);
        assert!(a2.relative_score > b2.relative_score);
        assert_eq!(a1.verdict, b1.verdict);
        assert_eq!(a2.verdict, b2.verdict);
    }

    #[test]
    fn huge_counts_checked_add_paths_reject_loudly() {
        // Audit 2026-12-20: every checked-add overflow branch
        // of `validate`, built through the public fields with
        // counts near usize::MAX. Each must reject loudly,
        // never wrap, saturate into agreement, or read exact.
        let profile = ScoringProfile::default();
        let mut cases: Vec<(&str, Violations, &str)> = Vec::new();
        // Form-map sum overflows (MAX + 1).
        let mut v = consistent_ideal();
        v.form_violations.insert("other".into(), usize::MAX);
        v.form_violations.insert("colour".into(), 1);
        v.form_issue_count = usize::MAX;
        cases.push(("form map sum", v, "form_violations counts overflow"));
        // Rule-map sum overflows (MAX + 1).
        let mut v = consistent_ideal();
        v.rule_violations.insert("symmetry".into(), usize::MAX);
        v.rule_violations.insert("count".into(), 1);
        v.rules_total = usize::MAX;
        v.contentful_rules_satisfied = 0;
        cases.push(("rule map sum", v, "rule_violations counts overflow"));
        // Matching + mismatches overflows (MAX + 1).
        let mut v = consistent_ideal();
        v.content_cells_matching = usize::MAX;
        v.cell_mismatches = 1;
        v.cells_total = usize::MAX;
        cases.push(("matching + mismatches", v, "!= cells_total"));
        // Contentful + rule violations overflows (MAX + 1).
        let mut v = consistent_ideal();
        v.contentful_rules_satisfied = usize::MAX;
        v.rule_violations.insert("symmetry".into(), 1);
        v.rules_total = usize::MAX;
        cases.push(("contentful + rules", v, "exceeds rules_total"));
        assert_eq!(cases.len(), 4);
        for (name, v, needle) in &cases {
            let err = v.validate().unwrap_err();
            assert!(err.contains(needle), "{name}: {err}");
            assert!(!v.exact_ideal(), "{name}");
            assert!(score_violations(1.0, v, &profile).is_err(), "{name}");
        }
    }

    #[test]
    fn huge_consistent_counts_never_wrap_closeness_or_penalty() {
        // Consistent counts above i64::MAX are representable
        // and must score without wrapping the i64 closeness
        // key (MAX as i64 == -1, and negating 2^63 panics in
        // debug / wraps in release) or emitting an infinite
        // penalty (invalid JSON, silently saturated score).
        let profile = ScoringProfile::default();
        // Exact ideal with matching = 2^63.
        let mut v = consistent_ideal();
        v.content_cells_matching = (i64::MAX as usize) + 1;
        v.cells_total = (i64::MAX as usize) + 1;
        assert!(v.validate().is_ok());
        assert!(v.exact_ideal());
        let scored = score_violations(1.0, &v, &profile).unwrap();
        assert_eq!(scored.relative_score, 1.0);
        assert_eq!(scored.closeness_key.1, i64::MAX);
        // Form count = 2^63 in one entry, count agreeing.
        let mut v = consistent_ideal();
        v.form_violations
            .insert("other".into(), (i64::MAX as usize) + 1);
        v.form_issue_count = (i64::MAX as usize) + 1;
        v.form_denominator = 1;
        assert!(v.validate().is_ok());
        let scored = score_violations(0.0, &v, &profile).unwrap();
        assert_eq!(scored.closeness_key.3, -i64::MAX);
        assert!(!scored.exact_ideal);
        assert!(scored.relative_score < 1.0);
        // Form count = usize::MAX: closeness stays most-negative
        // (saturated), never +1 as the wrapping cast gave.
        let mut v = consistent_ideal();
        v.form_violations.insert("other".into(), usize::MAX);
        v.form_issue_count = usize::MAX;
        v.form_denominator = 1;
        assert!(v.validate().is_ok());
        let scored = score_violations(0.0, &v, &profile).unwrap();
        assert_eq!(scored.closeness_key.3, -i64::MAX);
        // Penalty overflow: finite huge weight x huge raw count
        // must cap at f64::MAX, stay finite in JSON, and score
        // 1/(1+f64::MAX) -- effectively 0, never negative/NaN.
        let heavy = ScoringProfile {
            form_weight: 1e308,
            normalize: false,
            ..ScoringProfile::default()
        };
        let scored = score_violations(0.0, &v, &heavy).unwrap();
        assert_eq!(scored.penalty, f64::MAX);
        assert!(scored.penalty.is_finite());
        assert_eq!(scored.relative_score, 1.0 / (1.0 + f64::MAX));
        assert!(scored.relative_score < 1e-300);
        assert!(!scored.to_json().contains("inf"), "{}", scored.to_json());
    }

    #[test]
    #[should_panic(expected = "rule_violations counts overflow")]
    fn rule_violation_count_overflow_panics_loudly() {
        // The public sum helper cannot return an error; on
        // counts `validate` would reject it must fail loudly
        // in release too, never wrap to a small count.
        let mut v = consistent_ideal();
        v.rule_violations.insert("symmetry".into(), usize::MAX);
        v.rule_violations.insert("count".into(), 1);
        let _ = v.rule_violation_count();
    }

    #[test]
    #[should_panic(expected = "form_violations counts overflow")]
    fn form_violation_count_overflow_panics_loudly() {
        let mut v = consistent_ideal();
        v.form_violations.insert("other".into(), usize::MAX);
        v.form_violations.insert("colour".into(), 1);
        let _ = v.form_violation_count();
    }

    #[test]
    fn rule_weight_fallback_on_present_entry_without_override() {
        // Audit 2026-12-20: a present rule entry whose kind has
        // no per-kind override must be charged `rule_weight`
        // exactly (the branch the Kani harnesses never hit),
        // while a kind with an override keeps its override.
        let mut v = consistent_ideal();
        v.cells_total = 10;
        v.content_cells_matching = 10;
        v.rules_total = 4;
        v.contentful_rules_satisfied = 2;
        v.rule_violations.insert("count".into(), 1);
        v.rule_violations.insert("symmetry".into(), 1);
        let mut profile = ScoringProfile {
            name: "fallback".into(),
            cell_weight: 0.0,
            rule_weight: 3.0,
            form_weight: 0.0,
            semantic_weight: 0.0,
            normalize: false,
            ..ScoringProfile::default()
        };
        profile.rule_kind_weights.insert("symmetry".into(), 10.0);
        // count falls back to 3, symmetry uses override 10.
        let scored = score_violations(0.0, &v, &profile).unwrap();
        assert_eq!(scored.penalty, 13.0);
        // The fallback tracks rule_weight, not a constant.
        profile.rule_weight = 5.0;
        let scored = score_violations(0.0, &v, &profile).unwrap();
        assert_eq!(scored.penalty, 15.0);
        // No overrides at all: both entries fall back.
        profile.rule_weight = 3.0;
        profile.rule_kind_weights.clear();
        let scored = score_violations(0.0, &v, &profile).unwrap();
        assert_eq!(scored.penalty, 6.0);
        // Normalised fallback: (3 + 10) / 4 rules.
        profile.rule_kind_weights.insert("symmetry".into(), 10.0);
        profile.normalize = true;
        let scored = score_violations(0.0, &v, &profile).unwrap();
        assert_eq!(scored.penalty, 3.25);
        // Form fallback is the same shape: other -> form_weight,
        // trailing_period -> its override.
        let mut v = consistent_ideal();
        v.form_violations.insert("other".into(), 1);
        v.form_violations.insert("trailing_period".into(), 1);
        v.form_issue_count = 2;
        let mut profile = ScoringProfile {
            cell_weight: 0.0,
            rule_weight: 0.0,
            form_weight: 2.0,
            normalize: false,
            ..ScoringProfile::default()
        };
        profile
            .form_kind_weights
            .insert("trailing_period".into(), 7.0);
        let scored = score_violations(0.0, &v, &profile).unwrap();
        assert_eq!(scored.penalty, 9.0);
    }

    #[test]
    fn invalid_weights_every_slot_rejected() {
        // Audit 2026-12-20: NaN / +inf / -inf / negative in
        // every weight slot (4 scalars + per-rule-kind +
        // per-form-kind = 6 slots x 4 values = 24), plus
        // unknown kinds, must reject at validate and at
        // scoring time -- even for the exact ideal at verdict
        // 1, so no invalid profile can mint a full grade.
        let ideal = consistent_ideal();
        let bad_values = [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -0.5];
        let mut checked = 0usize;
        for bad in bad_values {
            let mut slots: Vec<ScoringProfile> = vec![
                ScoringProfile {
                    cell_weight: bad,
                    ..ScoringProfile::default()
                },
                ScoringProfile {
                    rule_weight: bad,
                    ..ScoringProfile::default()
                },
                ScoringProfile {
                    form_weight: bad,
                    ..ScoringProfile::default()
                },
                ScoringProfile {
                    semantic_weight: bad,
                    ..ScoringProfile::default()
                },
            ];
            let mut p = ScoringProfile::default();
            p.rule_kind_weights.insert("symmetry".into(), bad);
            slots.push(p);
            let mut p = ScoringProfile::default();
            p.form_kind_weights.insert("other".into(), bad);
            slots.push(p);
            assert_eq!(slots.len(), 6);
            for p in &slots {
                assert!(p.validate().is_err(), "{bad} in {p:?}");
                assert!(score_violations(1.0, &ideal, p).is_err(), "{bad}");
                checked += 1;
            }
        }
        assert_eq!(checked, 24);
        // Unknown kinds reject whatever the weight, valid or not.
        for bad in [1.0, f64::NAN, -1.0] {
            let mut p = ScoringProfile::default();
            p.rule_kind_weights.insert("bogus_rule".into(), bad);
            assert!(p.validate().is_err());
            assert!(score_violations(1.0, &ideal, &p).is_err());
            let mut p = ScoringProfile::default();
            p.form_kind_weights.insert("bogus_form".into(), bad);
            assert!(p.validate().is_err());
            assert!(score_violations(1.0, &ideal, &p).is_err());
        }
        // JSON surface: negative and overflow-to-infinite
        // weights and unknown kinds all reject at parse.
        for bad_json in [
            r#"{"rule_weight":-1}"#,
            r#"{"form_weight":-1}"#,
            r#"{"semantic_weight":-1}"#,
            r#"{"form_kind_weights":{"other":-1}}"#,
            r#"{"cell_weight":1e999}"#,
            r#"{"rule_kind_weights":{"symmetry":1e999}}"#,
            r#"{"rule_kind_weights":{"bogus_rule":1}}"#,
            r#"{"form_kind_weights":{"bogus_form":1}}"#,
        ] {
            assert!(ScoringProfile::from_json(bad_json).is_err(), "{bad_json}");
        }
        // -0.0 is finite and not negative: allowed, costs 0.
        let p = ScoringProfile {
            cell_weight: -0.0,
            rule_weight: -0.0,
            ..ScoringProfile::default()
        };
        assert!(p.validate().is_ok());
        let scored = score_violations(1.0, &ideal, &p).unwrap();
        assert_eq!(scored.penalty, 0.0);
        assert_eq!(scored.relative_score, 1.0);
    }

    #[test]
    fn consistent_input_fingerprint_unchanged_by_overflow_fix() {
        // FNV-1a fingerprint over a consistent-input grid
        // (verdict, exact flag, penalty bits, relative-score
        // bits, closeness key), computed before the
        // 2026-12-20 overflow fix; the fix must not move any
        // consistent-input score. Grid: 4 cell weights x 2 rule
        // weights x 2 form weights x 2 semantic weights x
        // normalize x count_form x ordering x rule-override x
        // form-override profiles, against mismatches 0..=3,
        // rule (count, symmetry) in {(0,0),(1,0),(0,1),(1,1),
        // (2,1)}, form (other, trailing) in {(0,0),(1,0),
        // (0,2),(1,1)}, semantic in {None, true, false}.
        let mut stream: Vec<u8> = Vec::new();
        let mut cases = 0usize;
        for cell_weight in [0.0, 0.5, 1.0, 2.0] {
            for rule_weight in [0.0, 3.0] {
                for form_weight in [0.0, 0.25] {
                    for semantic_weight in [0.0, 2.0] {
                        for normalize in [true, false] {
                            for count_form in [true, false] {
                                for ordering in [Ordering::CellFirst, Ordering::RuleFirst] {
                                    for rule_override in [false, true] {
                                        for form_override in [false, true] {
                                            let mut profile = ScoringProfile {
                                                name: "grid".into(),
                                                cell_weight,
                                                rule_weight,
                                                form_weight,
                                                semantic_weight,
                                                count_form,
                                                ordering,
                                                normalize,
                                                ..ScoringProfile::default()
                                            };
                                            if rule_override {
                                                profile
                                                    .rule_kind_weights
                                                    .insert("symmetry".into(), 10.0);
                                            }
                                            if form_override {
                                                profile
                                                    .form_kind_weights
                                                    .insert("trailing_period".into(), 7.0);
                                            }
                                            for mismatches in 0..=3usize {
                                                for (count_n, sym_n) in
                                                    [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1)]
                                                {
                                                    for (other_n, trail_n) in
                                                        [(0, 0), (1, 0), (0, 2), (1, 1)]
                                                    {
                                                        for semantic in
                                                            [None, Some(true), Some(false)]
                                                        {
                                                            let mut rule_violations =
                                                                BTreeMap::new();
                                                            if count_n > 0 {
                                                                rule_violations.insert(
                                                                    "count".into(),
                                                                    count_n,
                                                                );
                                                            }
                                                            if sym_n > 0 {
                                                                rule_violations.insert(
                                                                    "symmetry".into(),
                                                                    sym_n,
                                                                );
                                                            }
                                                            let mut form_violations =
                                                                BTreeMap::new();
                                                            if other_n > 0 {
                                                                form_violations.insert(
                                                                    "other".into(),
                                                                    other_n,
                                                                );
                                                            }
                                                            if trail_n > 0 {
                                                                form_violations.insert(
                                                                    "trailing_period".into(),
                                                                    trail_n,
                                                                );
                                                            }
                                                            let v = Violations {
                                                                cell_mismatches: mismatches,
                                                                cells_total: 10,
                                                                content_cells_matching: 10
                                                                    - mismatches,
                                                                rule_violations,
                                                                rules_total: 4,
                                                                contentful_rules_satisfied: 4
                                                                    - count_n
                                                                    - sym_n,
                                                                form_violations,
                                                                form_issue_count: other_n + trail_n,
                                                                form_denominator: 10,
                                                                semantic_correct: semantic,
                                                            };
                                                            let verdict = if v.exact_ideal() {
                                                                1.0
                                                            } else {
                                                                0.0
                                                            };
                                                            let scored = score_violations(
                                                                verdict, &v, &profile,
                                                            )
                                                            .unwrap();
                                                            stream.extend_from_slice(
                                                                &scored
                                                                    .verdict
                                                                    .to_bits()
                                                                    .to_le_bytes(),
                                                            );
                                                            stream.extend_from_slice(&[scored
                                                                .exact_ideal
                                                                as u8]);
                                                            stream.extend_from_slice(
                                                                &scored
                                                                    .penalty
                                                                    .to_bits()
                                                                    .to_le_bytes(),
                                                            );
                                                            stream.extend_from_slice(
                                                                &scored
                                                                    .relative_score
                                                                    .to_bits()
                                                                    .to_le_bytes(),
                                                            );
                                                            stream.extend_from_slice(
                                                                &scored
                                                                    .closeness_key
                                                                    .0
                                                                    .to_bits()
                                                                    .to_le_bytes(),
                                                            );
                                                            for part in [
                                                                scored.closeness_key.1,
                                                                scored.closeness_key.2,
                                                                scored.closeness_key.3,
                                                            ] {
                                                                stream.extend_from_slice(
                                                                    &part.to_le_bytes(),
                                                                );
                                                            }
                                                            cases += 1;
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(
            (cases, engine_core::fnv1a_of(stream)),
            (245_760, 2_088_809_750_309_793_253)
        );
    }

    #[test]
    fn headline_guard_rejects_wrong_answer_wins_profiles() {
        // Default profile headlines; boundary raw profile passes.
        assert!(ScoringProfile::default()
            .validate_headline(169, false)
            .is_ok());
        let boundary = ScoringProfile {
            cell_weight: 1.0 / 169.0,
            normalize: false,
            ..ScoringProfile::default()
        };
        assert!(boundary.validate_headline(169, false).is_ok());
        let cell_rule = ScoringProfile {
            cell_weight: 1.0,
            rule_weight: 2.0,
            ..ScoringProfile::default()
        };
        assert!(cell_rule.validate_headline(169, false).is_ok());
        // Every gaming variant is diagnostic-only.
        let variants = [
            ScoringProfile {
                cell_weight: 0.0,
                ..ScoringProfile::default()
            },
            ScoringProfile {
                cell_weight: 0.0,
                rule_weight: 1.0,
                ..ScoringProfile::default()
            },
            ScoringProfile {
                cell_weight: 0.0,
                form_weight: 1.0,
                ..ScoringProfile::default()
            },
            ScoringProfile {
                cell_weight: 0.0,
                semantic_weight: 1.0,
                ..ScoringProfile::default()
            },
            ScoringProfile {
                cell_weight: 1e308,
                ..ScoringProfile::default()
            },
            ScoringProfile {
                cell_weight: -1.0,
                ..ScoringProfile::default()
            },
            ScoringProfile {
                cell_weight: f64::NAN,
                ..ScoringProfile::default()
            },
            ScoringProfile {
                cell_weight: 1.0,
                form_weight: 1.0,
                count_form: false,
                ..ScoringProfile::default()
            },
            ScoringProfile {
                cell_weight: 1.0,
                semantic_weight: 1.0,
                ..ScoringProfile::default()
            },
        ];
        for (i, v) in variants.iter().enumerate() {
            assert!(v.validate_headline(169, false).is_err(), "variant {i}");
        }
        // Semantic weight is fine only when verifier-derived.
        let semantic = ScoringProfile {
            cell_weight: 1.0,
            semantic_weight: 1.0,
            ..ScoringProfile::default()
        };
        assert!(semantic.validate_headline(169, true).is_ok());
    }
}
