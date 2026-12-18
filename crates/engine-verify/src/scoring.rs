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

use crate::verify::WriteResult;
use engine_core::json_str;
use engine_core::program::RULE_KINDS;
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
                .map(|(k, v)| format!("{}: {}", json_str(k), v))
                .collect();
            format!("{{{}}}", inner.join(", "))
        };
        format!(
            "{{\"name\": {}, \"cell_weight\": {}, \"rule_weight\": {}, \
             \"rule_kind_weights\": {}, \"form_weight\": {}, \
             \"form_kind_weights\": {}, \"semantic_weight\": {}, \
             \"count_form\": {}, \"ordering\": {}, \"normalize\": {}}}",
            json_str(&self.name),
            self.cell_weight,
            self.rule_weight,
            map_json(&self.rule_kind_weights),
            self.form_weight,
            map_json(&self.form_kind_weights),
            self.semantic_weight,
            self.count_form,
            json_str(self.ordering.as_str()),
            self.normalize
        )
    }
}

/// The violation counts of one reply, the input to the relative
/// layer. Denominators are fixed per task so normalised penalties
/// stay monotone in the counts.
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
            form_issue_count: result.form_issue_count,
            form_denominator: form_denominator.max(1),
            semantic_correct,
        }
    }

    /// True iff the reply is the exact proven ideal: no content
    /// mismatch, no rule violation, no form issue, and not
    /// semantically wrong. This is fixed-core territory; no
    /// profile can redefine it.
    pub fn exact_ideal(&self) -> bool {
        self.cell_mismatches == 0
            && self.rule_violations.values().all(|&n| n == 0)
            && self.form_issue_count == 0
            && self.semantic_correct != Some(false)
    }

    /// Total rule violations across kinds.
    pub fn rule_violation_count(&self) -> usize {
        self.rule_violations.values().sum()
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
    /// Weighted violation penalty under the profile (>= 0).
    pub penalty: f64,
    /// Relative score in [0, 1]; 1.0 only for the exact ideal.
    pub relative_score: f64,
    /// Ordering key, larger = closer: verdict first (fixed),
    /// then the profile's ordering components.
    pub closeness_key: (f64, i64, i64, i64),
}

impl ProfileScore {
    /// Serialise to JSON.
    pub fn to_json(&self) -> String {
        format!(
            "{{\"profile\": {}, \"verdict\": {}, \"exact_ideal\": {}, \
             \"penalty\": {}, \"relative_score\": {}, \
             \"closeness_key\": [{}, {}, {}, {}]}}",
            json_str(&self.profile_name),
            self.verdict,
            self.exact_ideal,
            self.penalty,
            self.relative_score,
            self.closeness_key.0,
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
/// (non-negative) weights.
pub fn score_violations(
    verdict: f64,
    violations: &Violations,
    profile: &ScoringProfile,
) -> Result<ProfileScore, String> {
    profile.validate()?;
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
    let penalty = penalty.max(0.0);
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
    let form_component = if profile.count_form {
        -(violations.form_issue_count as i64)
    } else {
        0
    };
    let closeness_key = match profile.ordering {
        Ordering::CellFirst => (
            verdict,
            violations.content_cells_matching as i64,
            violations.contentful_rules_satisfied as i64,
            form_component,
        ),
        Ordering::RuleFirst => (
            verdict,
            violations.contentful_rules_satisfied as i64,
            violations.content_cells_matching as i64,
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
        let cells_total = 1 + rng.below(50) as usize;
        let mismatches = rng.below(cells_total as u64 + 1) as usize;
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
            rules_total: 11,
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
}
