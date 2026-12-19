//! Manual user-authored tests with separate criteria (Mohamed,
//! 2026-12-19).
//!
//! A user may write their own private test -- their questions,
//! their ideal answer, their possible (partially credited)
//! answers, their rubric criteria, their points and their score
//! thresholds/bands -- and run it through the engine's machinery
//! (deterministic scoring, error-pattern collection, two-model
//! patterned-thinking comparison) WITHOUT it ever becoming a
//! headline measurement. This is the deliberate counterpart of
//! the certified headline ruler:
//!
//! * Headline tasks are engine-generated, witness-first, with a
//!   certificate-proven unique ideal; judgement error inside that
//!   scope is zero by construction.
//! * Manual tasks are user-asserted. The engine does NOT prove
//!   the user's ideal is the unique correct answer, does NOT
//!   certify the question is unambiguous, and never lets a manual
//!   result into a headline score, leaderboard or verdict. Every
//!   report carries `headline:false`,
//!   `criteria:"user_defined_separate"` and
//!   `unique_ideal_proven:false` so the separation cannot be lost
//!   downstream.
//!
//! What the engine DOES guarantee here, deterministically:
//! scoring is a pure function of (suite, answers); points never
//! exceed the item maximum; an exact ideal match earns exactly
//! the item maximum; possible answers earn exactly their declared
//! points/fraction; rubric criteria earn their declared points
//! iff their declared terms are present; threshold bands are
//! monotone (validated) and the highest satisfied band wins;
//! missing answers score zero and are named, never silently
//! dropped; unknown answer ids are a loud error. Error patterns
//! reuse `error_patterns` unchanged, so a user can find the
//! error-pattern similarity between two models on their own test
//! exactly as on engine tasks -- labelled user-criteria, not
//! headline.
//!
//! Mirrored in `lean/ManualTests.lean`: bounded points, ideal
//! earns maximum, monotone bands pick the highest satisfied,
//! manual results are disjoint from headline verdicts, and
//! refutations (user-asserted ideal does not prove uniqueness;
//! equal manual totals do not imply equal error patterns).

use crate::adaptive::Track;
use crate::diagnostic::Axis;
use crate::error_patterns::{
    collect_patterns, full_comparison_json, ErrorKind, Modality, PatternObservation,
};
use engine_core::json_str;
use engine_text::custom::JsonValue;
use std::collections::{BTreeMap, BTreeSet};

/// How an answer is matched against ideal/possible answers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchMode {
    /// Equality after normalization (case/space/punctuation per
    /// the suite options).
    NormalizedExact,
    /// Normalized answer contains the normalized target.
    Contains,
    /// Both parse as numbers within the declared tolerance.
    Numeric,
    /// Token-set Jaccard similarity scaled to the points: full
    /// points only at similarity 1, proportional below, and zero
    /// below the declared floor.
    TokenOverlap,
}

impl MatchMode {
    /// Parse a match-mode name.
    pub fn parse(name: &str) -> Result<MatchMode, String> {
        Ok(match name {
            "exact" | "normalized_exact" => MatchMode::NormalizedExact,
            "contains" => MatchMode::Contains,
            "numeric" => MatchMode::Numeric,
            "token_overlap" => MatchMode::TokenOverlap,
            other => {
                return Err(format!(
                    "unknown match mode {other:?} (exact|contains|numeric|token_overlap)"
                ))
            }
        })
    }
    /// Canonical name.
    pub fn name(self) -> &'static str {
        match self {
            MatchMode::NormalizedExact => "exact",
            MatchMode::Contains => "contains",
            MatchMode::Numeric => "numeric",
            MatchMode::TokenOverlap => "token_overlap",
        }
    }
}

/// One user-declared possible answer with its credit: either
/// absolute `points` or a `fraction` of the item maximum.
#[derive(Clone, Debug)]
pub struct PossibleAnswer {
    /// The possible answer text.
    pub answer: String,
    /// Credit as a fraction of the item maximum, 0..=1.
    pub fraction: f64,
    /// Optional user label (e.g. "partial: right method").
    pub label: Option<String>,
}

/// One rubric criterion: declared terms whose presence in the
/// normalized answer earns declared points. Deterministic and
/// inspectable -- the user sees exactly why points were given.
#[derive(Clone, Debug)]
pub struct RubricCriterion {
    /// Criterion name (the user's own criteria wording).
    pub name: String,
    /// Terms; ALL must be present unless `any` is set.
    pub terms: Vec<String>,
    /// True: any one term suffices. False: all required.
    pub any: bool,
    /// Points earned when satisfied (within item maximum).
    pub points: f64,
}

/// One manual test item.
#[derive(Clone, Debug)]
pub struct ManualItem {
    /// Stable id (same id = same item across models).
    pub id: String,
    /// The user's question.
    pub question: String,
    /// The user's ideal answer (asserted, not proven unique).
    pub ideal_answer: String,
    /// Possible answers with partial credit.
    pub possible: Vec<PossibleAnswer>,
    /// Rubric criteria with points.
    pub rubric: Vec<RubricCriterion>,
    /// Maximum points for the item (> 0).
    pub max_points: f64,
    /// Fraction of max at/above which the item counts as passed
    /// for error-pattern purposes, 0..=1 (default 1.0: only the
    /// ideal passes; the user may lower it explicitly).
    pub pass_fraction: f64,
    /// Matching mode.
    pub match_mode: MatchMode,
    /// Numeric tolerance (numeric mode).
    pub tolerance: f64,
    /// Token-overlap floor below which credit is zero.
    pub overlap_floor: f64,
    /// Family/idea label for error patterns.
    pub family: String,
    /// Difficulty axis label for error patterns.
    pub axis: Axis,
    /// Modality label for error patterns.
    pub modality: Modality,
    /// Difficulty level label (user-declared).
    pub level: u64,
}

/// One score threshold band: reaching `min_fraction` of the
/// suite maximum earns this label (and optional mapped score).
/// Bands must be strictly increasing in `min_fraction`; the
/// highest satisfied band wins (monotone by validation).
#[derive(Clone, Debug)]
pub struct ScoreBand {
    /// Minimum fraction of suite maximum, 0..=1.
    pub min_fraction: f64,
    /// Band label (e.g. "excellent").
    pub label: String,
    /// Optional mapped score the user assigns to this band
    /// (e.g. fraction >= 0.9 counts as score 100).
    pub mapped_score: Option<f64>,
}

/// A whole manual suite: user criteria, separate from headline.
#[derive(Clone, Debug)]
pub struct ManualSuite {
    /// Suite name.
    pub name: String,
    /// Items (non-empty, unique ids).
    pub items: Vec<ManualItem>,
    /// Threshold bands, strictly increasing.
    pub bands: Vec<ScoreBand>,
    /// Normalize case-insensitively.
    pub case_insensitive: bool,
    /// Strip punctuation during normalization.
    pub strip_punctuation: bool,
}

impl ManualSuite {
    /// Suite maximum points.
    pub fn max_points(&self) -> f64 {
        self.items.iter().map(|i| i.max_points).sum()
    }

    /// Validate the suite loudly. A manual suite may define its
    /// own criteria, but incoherent criteria (duplicate ids,
    /// credit above the maximum, non-monotone bands, rubric
    /// points summing past the maximum) are rejected, never
    /// silently repaired.
    pub fn validate(&self) -> Result<(), String> {
        if self.items.is_empty() {
            return Err("manual suite must contain at least one item".into());
        }
        let mut ids = BTreeSet::new();
        for item in &self.items {
            if item.id.trim().is_empty() {
                return Err("manual item id must be non-empty".into());
            }
            if !ids.insert(item.id.clone()) {
                return Err(format!("duplicate manual item id {:?}", item.id));
            }
            if item.question.trim().is_empty() {
                return Err(format!("manual item {:?}: question is empty", item.id));
            }
            if item.ideal_answer.trim().is_empty() {
                return Err(format!(
                    "manual item {:?}: ideal_answer is empty (the user must declare an ideal)",
                    item.id
                ));
            }
            if !item.max_points.is_finite() || item.max_points <= 0.0 {
                return Err(format!(
                    "manual item {:?}: max_points must be finite and > 0",
                    item.id
                ));
            }
            if !(0.0..=1.0).contains(&item.pass_fraction) {
                return Err(format!(
                    "manual item {:?}: pass_fraction must be in 0..=1",
                    item.id
                ));
            }
            for p in &item.possible {
                if p.answer.trim().is_empty() {
                    return Err(format!(
                        "manual item {:?}: possible answer is empty",
                        item.id
                    ));
                }
                if !(0.0..=1.0).contains(&p.fraction) {
                    return Err(format!(
                        "manual item {:?}: possible-answer fraction {} outside 0..=1",
                        item.id, p.fraction
                    ));
                }
            }
            let rubric_total: f64 = item.rubric.iter().map(|c| c.points).sum();
            for c in &item.rubric {
                if c.terms.is_empty() || c.terms.iter().any(|t| t.trim().is_empty()) {
                    return Err(format!(
                        "manual item {:?}: rubric criterion {:?} needs non-empty terms",
                        item.id, c.name
                    ));
                }
                if !c.points.is_finite() || c.points < 0.0 {
                    return Err(format!(
                        "manual item {:?}: rubric criterion {:?} points must be finite and >= 0",
                        item.id, c.name
                    ));
                }
            }
            if rubric_total > item.max_points + 1e-9 {
                return Err(format!(
                    "manual item {:?}: rubric points {rubric_total} exceed max_points {}",
                    item.id, item.max_points
                ));
            }
            if item.tolerance < 0.0 || !item.tolerance.is_finite() {
                return Err(format!("manual item {:?}: bad tolerance", item.id));
            }
            if !(0.0..=1.0).contains(&item.overlap_floor) {
                return Err(format!(
                    "manual item {:?}: overlap_floor must be in 0..=1",
                    item.id
                ));
            }
        }
        let mut prev: Option<f64> = None;
        for band in &self.bands {
            if !(0.0..=1.0).contains(&band.min_fraction) {
                return Err(format!(
                    "score band {:?}: min_fraction outside 0..=1",
                    band.label
                ));
            }
            if let Some(p) = prev {
                if band.min_fraction <= p {
                    return Err(
                        "score bands must be strictly increasing in min_fraction (monotone thresholds)"
                            .into(),
                    );
                }
            }
            prev = Some(band.min_fraction);
        }
        Ok(())
    }

    /// Highest satisfied band for a fraction, if any.
    pub fn band_for(&self, fraction: f64) -> Option<&ScoreBand> {
        self.bands
            .iter()
            .rfind(|b| fraction + 1e-12 >= b.min_fraction)
    }
}

/// Normalize an answer for matching per suite options.
pub fn normalize(text: &str, case_insensitive: bool, strip_punctuation: bool) -> String {
    let mut s = text.trim().to_string();
    if strip_punctuation {
        s = s
            .chars()
            .map(|c| {
                if c.is_alphanumeric() || c.is_whitespace() {
                    c
                } else {
                    ' '
                }
            })
            .collect();
    }
    if case_insensitive {
        s = s.to_lowercase();
    }
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn tokens(text: &str) -> BTreeSet<String> {
    text.split_whitespace().map(|t| t.to_string()).collect()
}

/// Match quality of `answer` against one `target`, 0..=1.
fn match_quality(suite: &ManualSuite, item: &ManualItem, answer: &str, target: &str) -> f64 {
    let a = normalize(answer, suite.case_insensitive, suite.strip_punctuation);
    let t = normalize(target, suite.case_insensitive, suite.strip_punctuation);
    match item.match_mode {
        MatchMode::NormalizedExact => {
            if a == t {
                1.0
            } else {
                0.0
            }
        }
        MatchMode::Contains => {
            if !t.is_empty() && a.contains(&t) {
                1.0
            } else {
                0.0
            }
        }
        MatchMode::Numeric => {
            let parse = |s: &str| s.trim().parse::<f64>().ok();
            match (parse(answer), parse(target)) {
                (Some(x), Some(y)) if (x - y).abs() <= item.tolerance => 1.0,
                _ => 0.0,
            }
        }
        MatchMode::TokenOverlap => {
            let (ta, tt) = (tokens(&a), tokens(&t));
            if ta.is_empty() || tt.is_empty() {
                return 0.0;
            }
            let inter = ta.intersection(&tt).count() as f64;
            let union = ta.union(&tt).count() as f64;
            let j = inter / union;
            if j < item.overlap_floor {
                0.0
            } else {
                j
            }
        }
    }
}

/// How an item's points were earned (inspectable provenance).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CreditSource {
    /// Exact ideal match: full points.
    Ideal,
    /// A declared possible answer matched.
    Possible,
    /// Rubric criteria terms present.
    Rubric,
    /// Token-overlap partial credit against the ideal.
    Overlap,
    /// No credit.
    None,
    /// No answer supplied for the item.
    Missing,
}

impl CreditSource {
    /// Canonical name.
    pub fn name(self) -> &'static str {
        match self {
            CreditSource::Ideal => "ideal",
            CreditSource::Possible => "possible",
            CreditSource::Rubric => "rubric",
            CreditSource::Overlap => "overlap",
            CreditSource::None => "none",
            CreditSource::Missing => "missing",
        }
    }
}

/// Scored result for one item.
#[derive(Clone, Debug)]
pub struct ManualItemResult {
    /// Item id.
    pub id: String,
    /// Points earned, 0..=max_points.
    pub points: f64,
    /// Item maximum.
    pub max_points: f64,
    /// Fraction earned.
    pub fraction: f64,
    /// Passed the item's declared pass fraction.
    pub passed: bool,
    /// How credit was earned.
    pub source: CreditSource,
    /// Label of the matched possible answer, if any.
    pub matched_label: Option<String>,
    /// Rubric criteria satisfied, by name.
    pub criteria_met: Vec<String>,
    /// Error kind for pattern mining.
    pub kind: ErrorKind,
}

/// Scored result for one model on a manual suite.
#[derive(Clone, Debug)]
pub struct ManualReport {
    /// Model label supplied by the caller.
    pub model: String,
    /// Per-item results in suite order.
    pub items: Vec<ManualItemResult>,
    /// Total points.
    pub total_points: f64,
    /// Suite maximum.
    pub max_points: f64,
    /// Total fraction.
    pub fraction: f64,
    /// Highest satisfied band label, if bands declared.
    pub band: Option<String>,
    /// Mapped score of that band, if declared.
    pub mapped_score: Option<f64>,
    /// Items with no answer supplied (named, scored zero).
    pub missing: Vec<String>,
    /// Pattern observations for error-pattern machinery.
    pub observations: Vec<PatternObservation>,
}

fn classify(
    item: &ManualItem,
    answer: Option<&str>,
    fraction: f64,
    passed: bool,
    source: CreditSource,
) -> ErrorKind {
    match answer {
        None => ErrorKind::Empty,
        Some(a) if a.trim().is_empty() => ErrorKind::Empty,
        Some(_) if passed && fraction >= 1.0 - 1e-12 => ErrorKind::None,
        // Passed by the user's own threshold but not the ideal:
        // partial credit, recorded as content (not a strict pass
        // in the headline sense -- this is user criteria).
        Some(_) if passed => ErrorKind::Content,
        Some(_) if source == CreditSource::Rubric || source == CreditSource::Possible => {
            ErrorKind::Content
        }
        Some(_) => {
            let _ = item;
            ErrorKind::Content
        }
    }
}

/// Score one model's answers on a manual suite. Pure and
/// deterministic. Unknown answer ids are a loud error; missing
/// answers score zero and are named.
pub fn score_manual_suite(
    suite: &ManualSuite,
    model: &str,
    answers: &BTreeMap<String, String>,
) -> Result<ManualReport, String> {
    suite.validate()?;
    let known: BTreeSet<&str> = suite.items.iter().map(|i| i.id.as_str()).collect();
    for id in answers.keys() {
        if !known.contains(id.as_str()) {
            return Err(format!(
                "answer for unknown manual item id {id:?} (suite {:?})",
                suite.name
            ));
        }
    }
    let mut items = Vec::new();
    let mut missing = Vec::new();
    let mut observations = Vec::new();
    let mut total = 0.0f64;
    for (idx, item) in suite.items.iter().enumerate() {
        let answer = answers.get(&item.id);
        if answer.is_none() {
            missing.push(item.id.clone());
        }
        let (points, source, matched_label, criteria_met) = match answer {
            None => (0.0, CreditSource::Missing, None, Vec::new()),
            Some(ans) => {
                // Candidate credits; the best declared route wins,
                // capped at the item maximum. Ideal exact = max.
                let ideal_q = match_quality(suite, item, ans, &item.ideal_answer);
                let mut best = 0.0f64;
                let mut src = CreditSource::None;
                let mut label = None;
                if ideal_q >= 1.0 - 1e-12 {
                    best = item.max_points;
                    src = CreditSource::Ideal;
                } else if ideal_q > 0.0 {
                    best = ideal_q * item.max_points;
                    src = CreditSource::Overlap;
                }
                for p in &item.possible {
                    let q = match_quality(suite, item, ans, &p.answer);
                    if q > 0.0 {
                        let credit = q * p.fraction * item.max_points;
                        if credit > best {
                            best = credit;
                            src = CreditSource::Possible;
                            label = p.label.clone();
                        }
                    }
                }
                let norm = normalize(ans, suite.case_insensitive, suite.strip_punctuation);
                let mut met = Vec::new();
                let mut rubric_points = 0.0f64;
                for c in &item.rubric {
                    let hits = c.terms.iter().filter(|t| {
                        norm.contains(&normalize(
                            t,
                            suite.case_insensitive,
                            suite.strip_punctuation,
                        ))
                    });
                    let satisfied = if c.any {
                        hits.count() >= 1
                    } else {
                        hits.count() == c.terms.len()
                    };
                    if satisfied {
                        rubric_points += c.points;
                        met.push(c.name.clone());
                    }
                }
                if rubric_points > best {
                    best = rubric_points;
                    src = CreditSource::Rubric;
                    label = None;
                }
                (best.min(item.max_points), src, label, met)
            }
        };
        let fraction = if item.max_points > 0.0 {
            points / item.max_points
        } else {
            0.0
        };
        let passed = fraction + 1e-12 >= item.pass_fraction && answer.is_some();
        let kind = classify(item, answer.map(|s| s.as_str()), fraction, passed, source);
        total += points;
        observations.push(PatternObservation {
            task_id: item.id.clone(),
            track: Track::Custom,
            modality: item.modality,
            family: item.family.clone(),
            axis: item.axis,
            level: item.level,
            seed: idx as u64,
            passed,
            kind,
            content_error: Some(1.0 - fraction),
            form_error: Some(0.0),
        });
        items.push(ManualItemResult {
            id: item.id.clone(),
            points,
            max_points: item.max_points,
            fraction,
            passed,
            source,
            matched_label,
            criteria_met,
            kind,
        });
    }
    let max_points = suite.max_points();
    let fraction = if max_points > 0.0 {
        total / max_points
    } else {
        0.0
    };
    let band = suite.band_for(fraction);
    Ok(ManualReport {
        model: model.to_string(),
        items,
        total_points: total,
        max_points,
        fraction,
        band: band.map(|b| b.label.clone()),
        mapped_score: band.and_then(|b| b.mapped_score),
        missing,
        observations,
    })
}

fn num(v: &JsonValue) -> Option<f64> {
    match v {
        JsonValue::Int(s) => s.parse().ok(),
        JsonValue::Float(f) => Some(*f),
        _ => None,
    }
}

fn str_field(v: &JsonValue, key: &str) -> Option<String> {
    v.get(key).and_then(|x| x.as_str()).map(|s| s.to_string())
}

/// Parse a manual suite from JSON:
///
/// ```json
/// {"name":"my test","case_insensitive":true,
///  "bands":[{"min_fraction":0.9,"label":"excellent","mapped_score":100},
///           {"min_fraction":0.5,"label":"pass"}],
///  "items":[{"id":"q1","question":"...","ideal_answer":"...",
///            "possible":[{"answer":"...","fraction":0.5,"label":"partial"}],
///            "rubric":[{"name":"mentions X","terms":["x"],"points":2}],
///            "max_points":10,"pass_fraction":0.5,
///            "match":"exact","family":"logic","axis":"content",
///            "modality":"text","level":3}]}
/// ```
///
/// `headline:true` in the input is rejected loudly: manual
/// criteria can never declare themselves headline.
pub fn parse_manual_suite(v: &JsonValue) -> Result<ManualSuite, String> {
    if matches!(v.get("headline"), Some(JsonValue::Bool(true))) {
        return Err(
            "manual suite cannot declare headline:true -- user criteria are separate from the certified headline ruler"
                .into(),
        );
    }
    let items_v = match v.get("items") {
        Some(JsonValue::Arr(a)) => a.clone(),
        _ => return Err("manual suite needs an \"items\" array".into()),
    };
    let mut items = Vec::new();
    for iv in &items_v {
        let id = str_field(iv, "id").ok_or("manual item needs \"id\"")?;
        let max_points = iv.get("max_points").and_then(num).unwrap_or(1.0);
        let mut possible = Vec::new();
        if let Some(JsonValue::Arr(arr)) = iv.get("possible") {
            for pv in arr {
                let answer = match pv {
                    JsonValue::Str(s) => s.clone(),
                    _ => str_field(pv, "answer").ok_or("possible answer needs \"answer\"")?,
                };
                let fraction = match (
                    pv.get("fraction").and_then(num),
                    pv.get("points").and_then(num),
                ) {
                    (Some(f), _) => f,
                    (None, Some(p)) => {
                        if max_points > 0.0 {
                            p / max_points
                        } else {
                            0.0
                        }
                    }
                    (None, None) => 1.0,
                };
                possible.push(PossibleAnswer {
                    answer,
                    fraction,
                    label: str_field(pv, "label"),
                });
            }
        }
        let mut rubric = Vec::new();
        if let Some(JsonValue::Arr(arr)) = iv.get("rubric") {
            for cv in arr {
                let terms = match cv.get("terms") {
                    Some(JsonValue::Arr(ts)) => ts
                        .iter()
                        .filter_map(|t| t.as_str().map(|s| s.to_string()))
                        .collect(),
                    _ => Vec::new(),
                };
                rubric.push(RubricCriterion {
                    name: str_field(cv, "name").unwrap_or_else(|| "criterion".into()),
                    terms,
                    any: matches!(cv.get("any"), Some(JsonValue::Bool(true))),
                    points: cv.get("points").and_then(num).unwrap_or(0.0),
                });
            }
        }
        items.push(ManualItem {
            id,
            question: str_field(iv, "question").ok_or("manual item needs \"question\"")?,
            ideal_answer: str_field(iv, "ideal_answer")
                .ok_or("manual item needs \"ideal_answer\"")?,
            possible,
            rubric,
            max_points,
            pass_fraction: iv.get("pass_fraction").and_then(num).unwrap_or(1.0),
            match_mode: match str_field(iv, "match") {
                Some(m) => MatchMode::parse(&m)?,
                None => MatchMode::NormalizedExact,
            },
            tolerance: iv.get("tolerance").and_then(num).unwrap_or(0.0),
            overlap_floor: iv.get("overlap_floor").and_then(num).unwrap_or(0.0),
            family: str_field(iv, "family").unwrap_or_else(|| "manual".into()),
            axis: match str_field(iv, "axis") {
                Some(a) => Axis::parse(&a)?,
                None => Axis::Content,
            },
            modality: match str_field(iv, "modality") {
                Some(m) => Modality::parse(&m)?,
                None => Modality::Text,
            },
            level: iv
                .get("level")
                .and_then(|x| x.as_i64())
                .map(|n| n.max(0) as u64)
                .unwrap_or(0),
        });
    }
    let mut bands = Vec::new();
    if let Some(JsonValue::Arr(arr)) = v.get("bands") {
        for bv in arr {
            bands.push(ScoreBand {
                min_fraction: bv
                    .get("min_fraction")
                    .and_then(num)
                    .ok_or("score band needs \"min_fraction\"")?,
                label: str_field(bv, "label").ok_or("score band needs \"label\"")?,
                mapped_score: bv.get("mapped_score").and_then(num),
            });
        }
    }
    bands.sort_by(|a, b| {
        a.min_fraction
            .partial_cmp(&b.min_fraction)
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    let suite = ManualSuite {
        name: str_field(v, "name").unwrap_or_else(|| "manual".into()),
        items,
        bands,
        case_insensitive: !matches!(v.get("case_insensitive"), Some(JsonValue::Bool(false))),
        strip_punctuation: matches!(v.get("strip_punctuation"), Some(JsonValue::Bool(true))),
    };
    suite.validate()?;
    Ok(suite)
}

fn answers_from(v: &JsonValue) -> Result<BTreeMap<String, String>, String> {
    match v {
        JsonValue::Obj(pairs) => {
            let mut out = BTreeMap::new();
            for (k, val) in pairs {
                match val.as_str() {
                    Some(s) => {
                        out.insert(k.clone(), s.to_string());
                    }
                    None => return Err(format!("answer for {k:?} must be a string")),
                }
            }
            Ok(out)
        }
        _ => Err("answers must be an object {item_id: answer}".into()),
    }
}

/// JSON report for one model, with the separation labels always
/// present and error patterns collected.
pub fn manual_report_json(suite: &ManualSuite, report: &ManualReport) -> String {
    let items: Vec<String> = report
        .items
        .iter()
        .map(|r| {
            format!(
                "{{\"id\":{},\"points\":{:.4},\"max_points\":{:.4},\"fraction\":{:.4},\"passed\":{},\"source\":{},\"matched_label\":{},\"criteria_met\":[{}],\"error_kind\":{}}}",
                json_str(&r.id),
                r.points,
                r.max_points,
                r.fraction,
                r.passed,
                json_str(r.source.name()),
                r.matched_label
                    .as_deref()
                    .map(json_str)
                    .unwrap_or_else(|| "null".into()),
                r.criteria_met
                    .iter()
                    .map(|c| json_str(c))
                    .collect::<Vec<_>>()
                    .join(","),
                json_str(r.kind.name())
            )
        })
        .collect();
    let patterns: Vec<String> = collect_patterns(&report.observations)
        .iter()
        .map(|p| {
            format!(
                "{{\"pattern\":{},\"occurrences\":{},\"cell_trials\":{},\"rate\":{:.4},\"systematic\":{}}}",
                json_str(&p.key.label()),
                p.occurrences,
                p.cell_trials,
                p.rate,
                p.systematic
            )
        })
        .collect();
    format!(
        "{{\"kind\":\"manual_user_test\",\"headline\":false,\"criteria\":\"user_defined_separate\",\"unique_ideal_proven\":false,\"suite\":{},\"model\":{},\"total_points\":{:.4},\"max_points\":{:.4},\"fraction\":{:.4},\"band\":{},\"mapped_score\":{},\"missing\":[{}],\"items\":[{}],\"error_patterns\":[{}]}}",
        json_str(&suite.name),
        json_str(&report.model),
        report.total_points,
        report.max_points,
        report.fraction,
        report
            .band
            .as_deref()
            .map(json_str)
            .unwrap_or_else(|| "null".into()),
        report
            .mapped_score
            .map(|s| format!("{s:.4}"))
            .unwrap_or_else(|| "null".into()),
        report
            .missing
            .iter()
            .map(|m| json_str(m))
            .collect::<Vec<_>>()
            .join(","),
        items.join(","),
        patterns.join(",")
    )
}

/// Entry point for CLI/UI: input JSON is either
/// `{"suite":{...},"answers":{id:answer},"model":"A"}` (one
/// model) or `{"suite":{...},"models":{"A":{...},"B":{...}}}`
/// (two models: both reports plus error-pattern / patterned-
/// thinking comparison on the user's own test).
pub fn manual_from_json(input: &JsonValue) -> Result<String, String> {
    let suite_v = input.get("suite").ok_or("input needs \"suite\"")?;
    let suite = parse_manual_suite(suite_v)?;
    if let Some(JsonValue::Obj(models)) = input.get("models") {
        if models.len() != 2 {
            return Err(format!(
                "\"models\" must contain exactly two models for comparison, got {}",
                models.len()
            ));
        }
        let mut reports = Vec::new();
        for (name, answers_v) in models {
            let answers = answers_from(answers_v)?;
            reports.push(score_manual_suite(&suite, name, &answers)?);
        }
        let comparison =
            full_comparison_json(&reports[0].observations, &reports[1].observations, false)?;
        return Ok(format!(
            "{{\"kind\":\"manual_user_test_comparison\",\"headline\":false,\"criteria\":\"user_defined_separate\",\"unique_ideal_proven\":false,\"suite\":{},\"reports\":[{},{}],\"error_pattern_comparison\":{}}}",
            json_str(&suite.name),
            manual_report_json(&suite, &reports[0]),
            manual_report_json(&suite, &reports[1]),
            comparison
        ));
    }
    let answers_v = input
        .get("answers")
        .ok_or("input needs \"answers\" or \"models\"")?;
    let answers = answers_from(answers_v)?;
    let model = str_field(input, "model").unwrap_or_else(|| "model".into());
    let report = score_manual_suite(&suite, &model, &answers)?;
    Ok(manual_report_json(&suite, &report))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn suite_json() -> JsonValue {
        JsonValue::parse(
            r#"{"name":"my test",
                "bands":[{"min_fraction":0.5,"label":"pass"},
                         {"min_fraction":0.9,"label":"excellent","mapped_score":100}],
                "items":[
                  {"id":"q1","question":"2+2?","ideal_answer":"4",
                   "possible":[{"answer":"four","fraction":0.5,"label":"word form"}],
                   "max_points":10,"pass_fraction":0.5,"family":"arith","axis":"content"},
                  {"id":"q2","question":"explain","ideal_answer":"alpha beta",
                   "rubric":[{"name":"mentions alpha","terms":["alpha"],"points":3},
                             {"name":"mentions beta","terms":["beta"],"points":3}],
                   "max_points":6,"pass_fraction":0.5,"family":"explain","axis":"language"},
                  {"id":"q3","question":"value?","ideal_answer":"3.14","match":"numeric",
                   "tolerance":0.01,"max_points":4,"family":"arith","axis":"content"}
                ]}"#,
        )
        .unwrap()
    }

    fn answers(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    #[test]
    fn ideal_possible_rubric_numeric_and_bands() {
        let suite = parse_manual_suite(&suite_json()).unwrap();
        let r = score_manual_suite(
            &suite,
            "A",
            &answers(&[("q1", "four"), ("q2", "alpha only"), ("q3", "3.141")]),
        )
        .unwrap();
        // q1 possible 0.5*10=5, q2 rubric 3, q3 numeric ideal 4.
        assert_eq!(r.total_points, 12.0);
        assert_eq!(r.max_points, 20.0);
        assert_eq!(r.band.as_deref(), Some("pass"));
        assert_eq!(r.items[0].source, CreditSource::Possible);
        assert_eq!(r.items[0].matched_label.as_deref(), Some("word form"));
        assert_eq!(r.items[1].criteria_met, vec!["mentions alpha".to_string()]);
        assert_eq!(r.items[2].source, CreditSource::Ideal);
        let perfect = score_manual_suite(
            &suite,
            "A",
            &answers(&[("q1", "4"), ("q2", "alpha beta"), ("q3", "3.14")]),
        )
        .unwrap();
        assert_eq!(perfect.fraction, 1.0);
        assert_eq!(perfect.band.as_deref(), Some("excellent"));
        assert_eq!(perfect.mapped_score, Some(100.0));
    }

    #[test]
    fn missing_named_unknown_loud_headline_rejected() {
        let suite = parse_manual_suite(&suite_json()).unwrap();
        let r = score_manual_suite(&suite, "A", &answers(&[("q1", "4")])).unwrap();
        assert_eq!(r.missing, vec!["q2".to_string(), "q3".to_string()]);
        assert_eq!(r.total_points, 10.0);
        assert!(score_manual_suite(&suite, "A", &answers(&[("zz", "x")])).is_err());
        let bad = JsonValue::parse(
            r#"{"headline":true,"items":[{"id":"q","question":"?","ideal_answer":"a"}]}"#,
        )
        .unwrap();
        assert!(parse_manual_suite(&bad).is_err());
    }

    #[test]
    fn incoherent_criteria_rejected() {
        // Rubric past the maximum.
        let bad = JsonValue::parse(
            r#"{"items":[{"id":"q","question":"?","ideal_answer":"a","max_points":2,
               "rubric":[{"name":"c","terms":["a"],"points":3}]}]}"#,
        )
        .unwrap();
        assert!(parse_manual_suite(&bad).is_err());
        // Duplicate ids.
        let dup = JsonValue::parse(
            r#"{"items":[{"id":"q","question":"?","ideal_answer":"a"},
                          {"id":"q","question":"?","ideal_answer":"b"}]}"#,
        )
        .unwrap();
        assert!(parse_manual_suite(&dup).is_err());
        // Possible fraction above 1.
        let over = JsonValue::parse(
            r#"{"items":[{"id":"q","question":"?","ideal_answer":"a",
               "possible":[{"answer":"b","fraction":1.5}]}]}"#,
        )
        .unwrap();
        assert!(parse_manual_suite(&over).is_err());
    }

    #[test]
    fn two_model_error_pattern_comparison_on_user_test() {
        // Six same-family items: model A fails all the same way,
        // model B passes all -- patterns must separate them.
        let mut items = String::new();
        for i in 0..6 {
            items.push_str(&format!(
                "{{\"id\":\"q{i}\",\"question\":\"?\",\"ideal_answer\":\"yes\",\"max_points\":1,\"family\":\"logic\",\"axis\":\"content\"}},"
            ));
        }
        items.pop();
        let input = JsonValue::parse(&format!(
            "{{\"suite\":{{\"name\":\"t\",\"items\":[{items}]}},\"models\":{{\"A\":{{\"q0\":\"no\",\"q1\":\"no\",\"q2\":\"no\",\"q3\":\"no\",\"q4\":\"no\",\"q5\":\"no\"}},\"B\":{{\"q0\":\"yes\",\"q1\":\"yes\",\"q2\":\"yes\",\"q3\":\"yes\",\"q4\":\"yes\",\"q5\":\"yes\"}}}}}}"
        ))
        .unwrap();
        let out = manual_from_json(&input).unwrap();
        assert!(out.contains("\"headline\":false"), "{out}");
        assert!(out.contains("\"unique_ideal_proven\":false"), "{out}");
        assert!(out.contains("thinking_similarity_pct"), "{out}");
        assert!(out.contains("exclusive_a"), "{out}");
    }

    #[test]
    fn token_overlap_partial_credit() {
        let v = JsonValue::parse(
            r#"{"items":[{"id":"q","question":"?","ideal_answer":"alpha beta gamma",
               "match":"token_overlap","overlap_floor":0.2,"max_points":9}]}"#,
        )
        .unwrap();
        let suite = parse_manual_suite(&v).unwrap();
        let r = score_manual_suite(&suite, "A", &answers(&[("q", "alpha beta")])).unwrap();
        // Jaccard 2/3 of 9 = 6.
        assert!((r.total_points - 6.0).abs() < 1e-9, "{}", r.total_points);
        assert_eq!(r.items[0].source, CreditSource::Overlap);
    }
}
