//! Provider-neutral offline replay/report analysis of result
//! JSONL files.
//!
//! This module only *reads* rows that measurement runners have
//! already produced; it never calls a provider, never generates
//! tasks, and never changes the headline ruler (strict remains
//! exactly `verdict == 1`). Every derived number below is a
//! descriptive replay summary over the supplied rows, labelled
//! as such in the output (`"descriptive_only": true`,
//! `"headline_ruler_changed": false`).
//!
//! Recognised row fields (top level, or nested under `params`
//! / `metadata` where that is how a runner recorded them):
//! `id` (fallback `task_id`), `attempt`, `family`, `track`,
//! `level`, `density` (usually `params.density`), `language`
//! (usually `params.language`), `pair_id`, `verdict`,
//! `content_error_rate`, `form_error_rate`, `economy`
//! (fallback `economy_score`, else derived as
//! `min(1.25, canonical_length / model_length)` when both lengths
//! are present), `model_length`, and `canonical_length`.
//!
//! Row accounting is explicit and lossless:
//!
//! * a *scored* row carries a numeric `verdict` of exactly
//!   0 or 1 (the binary headline verdict; a fractional verdict
//!   is corrupt evidence, as in the leaderboard);
//! * identical scored rows (every recognised field above
//!   equal, including `attempt`) collapse into one and are
//!   counted in `duplicates_collapsed` — distinct attempts of
//!   the same `id` are *not* duplicates and are retained for
//!   the repeatability summary, but two *differing* rows for
//!   the same (`id`, `attempt`) are a loud error, never
//!   double-counted in the denominator;
//! * *error* rows (`error` present, no numeric verdict) and
//!   *partial* rows (flagged partial/incomplete, raw unscored
//!   replies, or scored rows missing `content_error_rate`) are
//!   counted, never silently dropped; a row carrying both a
//!   non-empty `error` and a verdict is loud, never scored as
//!   a model result. Flagged-partial and missing-content rows
//!   that do carry a verdict stay in the strict denominator
//!   (historical accounting) and are named in `partial`;
//! * labels whose scored task-id sets differ carry an explicit
//!   comparability warning with per-label denominators.
//!
//! Sections per label: strict rate with Wilson, Hoeffding and
//! empirical-Bernstein 95% intervals (the latter two
//! distribution-free, coverage conditional on the declared
//! premise at `COVERAGE_ALPHA`), an anytime-valid e-process
//! section beside those intervals (strict-verdict stream in
//! supplied row order, per-family streams, e-BH across
//! families; diagnostic-only with the headline gate closed,
//! because no replayed stream's factor premise is discharged
//! here — see `eprocess_json`), a cluster-robust section
//! beside it (families as clusters: ANOVA ICC, Kish DEFF,
//! effective n, task-weighted sandwich SE and cluster-t
//! interval vs the naive per-task width; diagnostic-only
//! with the headline gate closed, because replayed rows do
//! not discharge the cluster premises — see
//! `cluster_robust_json`),
//! repeatability across attempts of the same `id`, descriptive
//! difficulty bands by family/track/level, a noise-dose curve
//! grouped by (density, level) with trapezoidal area, a
//! correctness-gated READ Pareto frontier (`verdict == 1`
//! points only, minimising `model_length` and maximising
//! `economy`), and a cross-lingual invariance summary when
//! both `language` and `pair_id` are present (an explicit
//! `no_data` status otherwise).

use engine_audit::cluster::{cluster_report, ClusterCount, ClusterPremise, CLUSTER_ALPHA};
use engine_audit::cluster_branch::{branch_cluster_report, BranchInput};
use engine_audit::eprocess::{
    e_bh, EProcess, PremiseStatus, EBH_ALPHA, EPROCESS_ALPHA, STRICT_DESIGN_P1, STRICT_NULL_P0,
};
use engine_text::custom::JsonValue;
use std::collections::BTreeMap;

/// z for a two-sided 95% Wilson score interval.
pub const WILSON_Z_95: f64 = 1.959_963_984_540_054;

/// Wilson 95% score interval for `passes / n`; `None` when
/// `n == 0` (no data is reported as no data, never as zero).
pub fn wilson_interval(passes: usize, n: usize) -> Option<(f64, f64)> {
    if n == 0 || passes > n {
        // passes > n would take sqrt of a negative and yield
        // a NaN interval; impossible counts are no data.
        return None;
    }
    let n = n as f64;
    let p = passes as f64 / n;
    let z = WILSON_Z_95;
    let denom = 1.0 + z * z / n;
    let centre = (p + z * z / (2.0 * n)) / denom;
    let half = z * ((p * (1.0 - p) + z * z / (4.0 * n)) / n).sqrt() / denom;
    // Snap float dust at the boundaries (p = 0 / p = 1 give
    // exact 0 / 1 mathematically).
    let snap = |x: f64| {
        let x = x.clamp(0.0, 1.0);
        if x < 1e-12 {
            0.0
        } else if x > 1.0 - 1e-12 {
            1.0
        } else {
            x
        }
    };
    Some((snap(centre - half), snap(centre + half)))
}

/// Alpha for the distribution-free coverage intervals below
/// (95% nominal). The coverage statement is CONDITIONAL and
/// the premise is declared wherever the intervals are emitted:
/// coverage >= 1 - alpha holds only for independent scores in
/// [0, 1] with a fixed, non-adaptive n and statistic, and the
/// exponential tail bound itself is a declared premise (core
/// Lean has no exp/log; see `lean/CoverageIntervals.lean`,
/// `conditional_coverage`). Dependence or data-chosen
/// statistics destroy coverage (proved counterexamples there:
/// coverage exactly 0 under perfect dependence), so these
/// intervals must never be read as unconditional guarantees
/// for a battery whose tasks are not independent draws.
pub const COVERAGE_ALPHA: f64 = 0.05;

/// Hoeffding 95% interval for `passes / n`: half-width
/// `sqrt(ln(2/alpha) / (2n))`, clamped to [0, 1]. `None`
/// when `n == 0` or `passes > n` (no data / impossible
/// counts, as in `wilson_interval`).
pub fn hoeffding_interval(passes: usize, n: usize) -> Option<(f64, f64)> {
    if n == 0 || passes > n {
        return None;
    }
    let half = hoeffding_half_width(n);
    let p = passes as f64 / n as f64;
    Some(((p - half).clamp(0.0, 1.0), (p + half).clamp(0.0, 1.0)))
}

/// Hoeffding half-width at `COVERAGE_ALPHA`; `n >= 1`.
pub fn hoeffding_half_width(n: usize) -> f64 {
    ((2.0 / COVERAGE_ALPHA).ln() / (2.0 * n as f64)).sqrt()
}

/// Empirical-Bernstein (Maurer–Pontil) 95% interval for
/// `passes / n`: half-width
/// `sqrt(2 * v * ln(2/alpha) / n) + 7 * ln(2/alpha) / (3(n-1))`
/// with Bernoulli sample variance `v = phat(1-phat) * n/(n-1)`,
/// clamped to [0, 1]. The penalty term is not optional:
/// dropping it shrinks the interval and coverage does not
/// transfer (Lean `eb_penalty_monotone` + dependence
/// refutation). Unlike a Wald interval the half-width at
/// `phat = 0` is the positive penalty, never 0. `None` when
/// `n < 2` (sample variance undefined) or `passes > n`.
pub fn empirical_bernstein_interval(passes: usize, n: usize) -> Option<(f64, f64)> {
    if n < 2 || passes > n {
        return None;
    }
    let half = empirical_bernstein_half_width(passes, n);
    let p = passes as f64 / n as f64;
    Some(((p - half).clamp(0.0, 1.0), (p + half).clamp(0.0, 1.0)))
}

/// Empirical-Bernstein half-width at `COVERAGE_ALPHA`;
/// requires `n >= 2` and `passes <= n`.
pub fn empirical_bernstein_half_width(passes: usize, n: usize) -> f64 {
    let n_f = n as f64;
    let p = passes as f64 / n_f;
    let v = p * (1.0 - p) * n_f / (n_f - 1.0);
    let l = (2.0 / COVERAGE_ALPHA).ln();
    (2.0 * v * l / n_f).sqrt() + 7.0 * l / (3.0 * (n_f - 1.0))
}

/// Descriptive difficulty band for an observed pass rate:
/// `easy >= 0.8`, `medium >= 0.5`, `hard >= 0.2`, else
/// `extreme`. A non-finite rate is `no_data`, never
/// `extreme` (every NaN comparison is false, so an unguarded
/// chain would rank no-data as hardest). Descriptive only:
/// a band describes these rows, it is not a calibrated
/// difficulty claim.
pub fn difficulty_band(rate: f64) -> &'static str {
    if !rate.is_finite() {
        "no_data"
    } else if rate >= 0.8 {
        "easy"
    } else if rate >= 0.5 {
        "medium"
    } else if rate >= 0.2 {
        "hard"
    } else {
        "extreme"
    }
}

/// One deduplicated scored row, reduced to the recognised
/// replay fields.
#[derive(Clone, Debug, PartialEq)]
struct Row {
    id: String,
    attempt: Option<String>,
    family: String,
    track: String,
    level: Option<String>,
    density: Option<String>,
    language: Option<String>,
    pair_id: Option<String>,
    verdict: f64,
    content_error_rate: Option<f64>,
    form_error_rate: Option<f64>,
    economy: Option<f64>,
    model_length: Option<f64>,
    canonical_length: Option<f64>,
    /// READ-shaped row (explicit read track/family, or carrying
    /// READ length/economy fields as rescored READ rows do).
    read_shaped: bool,
}

impl Row {
    fn strict(&self) -> bool {
        self.verdict == 1.0
    }
}

/// Offline analysis of one labelled result file.
#[derive(Clone, Debug)]
pub struct LabelAnalysis {
    /// Caller-supplied label (`LABEL=results.jsonl`).
    pub label: String,
    /// Non-blank JSONL rows read.
    pub total_rows: usize,
    /// Scored rows before deduplication.
    pub scored_rows_raw: usize,
    /// Scored rows after collapsing identical duplicates.
    pub scored_rows: usize,
    /// Identical scored rows collapsed.
    pub duplicates_collapsed: usize,
    /// Partial rows (flagged, raw unscored, or scored without
    /// a content error rate); counted, never dropped.
    pub partial_rows: usize,
    /// Error rows (provider/runner error, no numeric verdict).
    pub error_rows: usize,
    /// Rows with no numeric verdict (error rows included).
    pub unscored_rows: usize,
    /// Distinct rows that are partial and/or error rows.
    pub partial_or_error_rows: usize,
    rows: Vec<Row>,
}

impl LabelAnalysis {
    /// Strict passes (`verdict == 1`) among deduplicated rows.
    pub fn strict_passes(&self) -> usize {
        self.rows.iter().filter(|r| r.strict()).count()
    }

    /// Strict rate, or `None` when nothing was scored.
    pub fn strict_rate(&self) -> Option<f64> {
        (self.scored_rows > 0).then_some(self.strict_passes() as f64 / self.scored_rows as f64)
    }
}

fn num(v: Option<&JsonValue>) -> Option<f64> {
    match v {
        Some(JsonValue::Int(s)) => s.parse().ok(),
        Some(JsonValue::Float(f)) if f.is_finite() => Some(*f),
        // Runners sometimes record params as strings ("2").
        Some(JsonValue::Str(s)) => s.trim().parse::<f64>().ok().filter(|f| f.is_finite()),
        _ => None,
    }
}

/// A field as a normalised string: strings verbatim (trimmed,
/// empty = absent), numbers in canonical form (`2.0` -> `"2"`).
fn text(v: Option<&JsonValue>) -> Option<String> {
    match v {
        Some(JsonValue::Str(s)) => {
            let s = s.trim();
            (!s.is_empty()).then(|| s.to_string())
        }
        Some(JsonValue::Int(s)) => Some(normalise_int(s)),
        Some(JsonValue::Float(f)) if f.is_finite() => Some(fmt_num(*f)),
        _ => None,
    }
}

fn normalise_int(s: &str) -> String {
    let neg = s.starts_with('-');
    let digits = s.trim_start_matches('-').trim_start_matches('0');
    if digits.is_empty() {
        "0".to_string()
    } else if neg {
        format!("-{digits}")
    } else {
        digits.to_string()
    }
}

/// Look `key` up in a params-like value: an object, an array
/// of `[key, value]` pairs, or a `k=v,k=v` string.
fn param_get<'a>(params: Option<&'a JsonValue>, key: &str) -> Option<&'a JsonValue> {
    match params {
        Some(obj @ JsonValue::Obj(_)) => obj.get(key),
        Some(JsonValue::Arr(items)) => items.iter().find_map(|item| match item {
            JsonValue::Arr(pair) if pair.len() == 2 && pair[0].as_str() == Some(key) => {
                Some(&pair[1])
            }
            _ => None,
        }),
        _ => None,
    }
}

fn param_string(params: Option<&JsonValue>, key: &str) -> Option<String> {
    if let Some(v) = param_get(params, key) {
        return text(Some(v));
    }
    if let Some(JsonValue::Str(s)) = params {
        for part in s.split([',', ';', '|']) {
            if let Some((k, v)) = part.split_once('=') {
                if k.trim() == key && !v.trim().is_empty() {
                    return Some(v.trim().to_string());
                }
            }
        }
    }
    None
}

/// Field lookup across the places runners record it: top
/// level first, then `params`, then `metadata`, then
/// `metadata.params`.
fn field<'a>(row: &'a JsonValue, key: &str) -> Option<&'a JsonValue> {
    row.get(key)
        .filter(|v| !matches!(v, JsonValue::Null))
        .or_else(|| param_get(row.get("params"), key))
        .or_else(|| row.get("metadata").and_then(|m| m.get(key)))
        .or_else(|| {
            row.get("metadata")
                .and_then(|m| param_get(m.get("params"), key))
        })
        .filter(|v| !matches!(v, JsonValue::Null))
}

fn field_text(row: &JsonValue, key: &str) -> Option<String> {
    text(field(row, key)).or_else(|| param_string(row.get("params"), key))
}

fn field_num(row: &JsonValue, key: &str) -> Option<f64> {
    num(field(row, key)).or_else(|| param_string(row.get("params"), key)?.parse().ok())
}

fn truthy(v: Option<&JsonValue>) -> bool {
    matches!(v, Some(JsonValue::Bool(true)))
        || matches!(v, Some(JsonValue::Str(s)) if s.eq_ignore_ascii_case("true"))
}

fn status_text(row: &JsonValue) -> String {
    ["status", "state", "result_status"]
        .iter()
        .find_map(|k| field_text(row, k))
        .unwrap_or_default()
        .to_ascii_lowercase()
}

/// Analyse one labelled JSONL text. Bad JSON, a non-object
/// row, a scored row without an `id`, or an out-of-range
/// verdict/error rate is a loud error naming the line —
/// replay must never silently reinterpret a row.
pub fn analyze_jsonl(label: &str, text: &str) -> Result<LabelAnalysis, String> {
    let mut out = LabelAnalysis {
        label: label.to_string(),
        total_rows: 0,
        scored_rows_raw: 0,
        scored_rows: 0,
        duplicates_collapsed: 0,
        partial_rows: 0,
        error_rows: 0,
        unscored_rows: 0,
        partial_or_error_rows: 0,
        rows: Vec::new(),
    };
    for (lineno, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        out.total_rows += 1;
        let at = format!("{label} line {}", lineno + 1);
        let row = JsonValue::parse(line).map_err(|e| format!("{at}: bad JSON: {e}"))?;
        if !matches!(row, JsonValue::Obj(_)) {
            return Err(format!("{at}: row is not a JSON object"));
        }
        let verdict = num(row.get("verdict"));
        let status = status_text(&row);
        let has_error = match row.get("error") {
            Some(JsonValue::Null) | None => false,
            Some(JsonValue::Str(s)) => !s.trim().is_empty(),
            Some(_) => true,
        } || (verdict.is_none()
            && (status.contains("error") || status.contains("failed")));
        let flagged_partial = truthy(row.get("partial"))
            || truthy(row.get("incomplete"))
            || status.contains("partial")
            || status.contains("incomplete")
            || status.contains("truncated");
        if has_error && verdict.is_some() {
            return Err(format!(
                "{at}: row carries both an error and a verdict; refusing to \
                 count a provider error as a model result or to guess which it is"
            ));
        }
        let Some(verdict) = verdict else {
            out.unscored_rows += 1;
            if has_error {
                out.error_rows += 1;
            } else {
                // Raw reply / prompt-only row: partial evidence.
                out.partial_rows += 1;
            }
            out.partial_or_error_rows += 1;
            continue;
        };
        if !(verdict == 0.0 || verdict == 1.0) {
            return Err(format!(
                "{at}: verdict {verdict} is not exactly 0 or 1 (binary headline verdict)"
            ));
        }
        let content_error_rate = field_num(&row, "content_error_rate");
        let form_error_rate = field_num(&row, "form_error_rate");
        for (name, value) in [
            ("content_error_rate", content_error_rate),
            ("form_error_rate", form_error_rate),
        ] {
            if let Some(v) = value {
                if !(0.0..=1.0).contains(&v) {
                    return Err(format!("{at}: {name} {v} outside [0, 1]"));
                }
            }
        }
        let partial = flagged_partial || content_error_rate.is_none();
        if partial {
            out.partial_rows += 1;
            out.partial_or_error_rows += 1;
        }
        let id = field_text(&row, "id")
            .or_else(|| field_text(&row, "task_id"))
            .ok_or_else(|| format!("{at}: scored row without id"))?;
        let family = field_text(&row, "family")
            .or_else(|| field_text(&row, "extension"))
            .unwrap_or_else(|| "unknown".to_string());
        let model_length = field_num(&row, "model_length");
        let canonical_length = field_num(&row, "canonical_length");
        for (name, value) in [
            ("model_length", model_length),
            ("canonical_length", canonical_length),
        ] {
            if let Some(v) = value {
                // `v < 0.0` alone lets NaN through (every NaN
                // comparison is false), and the params-string
                // numeric path can carry NaN/inf lengths: a NaN
                // model_length reached the READ Pareto scan and
                // hung it. Non-finite lengths are loud, like
                // non-finite economy already was.
                if !v.is_finite() || v < 0.0 {
                    return Err(format!("{at}: {name} {v} is negative or non-finite"));
                }
            }
        }
        let economy = field_num(&row, "economy")
            .or_else(|| field_num(&row, "economy_score"))
            .or_else(|| match (canonical_length, model_length) {
                // Ruler v2 derived economy caps at 1.25.
                (Some(c), Some(m)) if m > 0.0 => Some((c / m).min(1.25)),
                _ => None,
            });
        if let Some(e) = economy {
            if !e.is_finite() || !(0.0..=1.25).contains(&e) {
                return Err(format!("{at}: economy {e} outside [0, 1.25] (ruler v2)"));
            }
        }
        let explicit_track = field_text(&row, "track");
        let read_shaped = explicit_track
            .as_deref()
            .is_some_and(|t| t.to_ascii_lowercase().contains("read"))
            || family.to_ascii_lowercase().contains("read")
            || model_length.is_some()
            || canonical_length.is_some();
        let track = explicit_track.unwrap_or_else(|| {
            crate::leaderboard::track_of(&family, &id, field_text(&row, "extension").as_deref())
                .map(|t| t.name().to_string())
                .unwrap_or_else(|_| "unknown".to_string())
        });
        // `languages` (plural) names a set in mixed-language
        // rows; only a single value counts as this row's
        // language for cross-lingual pairing.
        let language = field_text(&row, "language").or_else(|| {
            field_text(&row, "languages").filter(|s| !s.contains(',') && !s.contains('+'))
        });
        let parsed = Row {
            id,
            attempt: field_text(&row, "attempt"),
            family,
            track,
            level: field_text(&row, "level"),
            density: field_text(&row, "density"),
            language,
            pair_id: field_text(&row, "pair_id"),
            verdict,
            content_error_rate,
            form_error_rate,
            economy,
            model_length,
            canonical_length,
            read_shaped,
        };
        out.scored_rows_raw += 1;
        if out.rows.contains(&parsed) {
            out.duplicates_collapsed += 1;
        } else if let Some(prev) = out
            .rows
            .iter()
            .find(|r| r.id == parsed.id && r.attempt == parsed.attempt)
        {
            // Same task, same attempt, differing evidence:
            // double-counting it would corrupt the denominator
            // (one pass + one fail for a single attempt).
            return Err(format!(
                "{at}: duplicate scored rows for id {:?} attempt {:?} disagree \
                 (verdict {}/{}, content_error_rate {:?}/{:?}); refusing to \
                 double-count or average",
                parsed.id,
                parsed.attempt,
                prev.verdict,
                parsed.verdict,
                prev.content_error_rate,
                parsed.content_error_rate
            ));
        } else {
            out.rows.push(parsed);
        }
    }
    out.scored_rows = out.rows.len();
    Ok(out)
}

/// Analyse several labelled inputs, preserving input order.
/// Duplicate or empty labels are a loud error: silently
/// merging two files under one label would corrupt the replay.
pub fn analyze_inputs(inputs: &[(String, String)]) -> Result<Vec<LabelAnalysis>, String> {
    let mut seen: Vec<&str> = Vec::new();
    let mut out = Vec::new();
    for (label, text) in inputs {
        if label.trim().is_empty() {
            return Err("analyze label must not be empty".into());
        }
        if seen.contains(&label.as_str()) {
            return Err(format!("duplicate analyze label {label:?}"));
        }
        seen.push(label);
        out.push(analyze_jsonl(label, text)?);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// JSON rendering helpers
// ---------------------------------------------------------------------------

fn fmt_num(x: f64) -> String {
    if !x.is_finite() {
        // No data: a bare NaN/inf token is invalid JSON and
        // would poison every downstream parser, not just this
        // field.
        "null".to_string()
    } else if x == 0.0 {
        "0".to_string() // also normalises -0
    } else if x == x.trunc() && x.abs() < 1e15 {
        format!("{}", x as i64)
    } else {
        format!("{x}")
    }
}

fn opt_num(x: Option<f64>) -> String {
    x.map(fmt_num).unwrap_or_else(|| "null".to_string())
}

/// A normalised field value as JSON: number when it parses as
/// one, string otherwise, `null` when absent.
fn value_json(v: &Option<String>) -> String {
    match v {
        None => "null".to_string(),
        Some(s) => match s.parse::<f64>() {
            Ok(n) if n.is_finite() => fmt_num(n),
            _ => engine_core::json_str(s),
        },
    }
}

fn wilson_json(passes: usize, n: usize) -> String {
    match wilson_interval(passes, n) {
        Some((low, high)) => format!(
            "{{\"low\":{},\"high\":{},\"z\":{}}}",
            fmt_num(low),
            fmt_num(high),
            fmt_num(WILSON_Z_95)
        ),
        None => "null".to_string(),
    }
}

fn coverage_json(passes: usize, n: usize) -> String {
    // Distribution-free intervals beside Wilson. Coverage is
    // conditional on the declared premise (see COVERAGE_ALPHA
    // and the report-level `coverage_intervals` metadata);
    // `null` is no data, never a zero-width interval.
    let one = |iv: Option<(f64, f64)>, half: f64| match iv {
        Some((low, high)) => format!(
            "{{\"low\":{},\"high\":{},\"half_width\":{},\"alpha\":{}}}",
            fmt_num(low),
            fmt_num(high),
            fmt_num(half),
            fmt_num(COVERAGE_ALPHA)
        ),
        None => "null".to_string(),
    };
    format!(
        "\"hoeffding95\":{},\"empirical_bernstein95\":{}",
        one(
            hoeffding_interval(passes, n),
            if n >= 1 { hoeffding_half_width(n) } else { 0.0 }
        ),
        one(
            empirical_bernstein_interval(passes, n),
            if n >= 2 && passes <= n {
                empirical_bernstein_half_width(passes, n)
            } else {
                0.0
            }
        )
    )
}

fn rate_json(passes: usize, n: usize) -> String {
    let rate = (n > 0).then_some(passes as f64 / n as f64);
    format!(
        "{{\"n\":{},\"passes\":{},\"rate\":{},\"wilson95\":{},{}}}",
        n,
        passes,
        opt_num(rate),
        wilson_json(passes, n),
        coverage_json(passes, n)
    )
}

fn mean_json(values: &[f64]) -> String {
    // Non-finite inputs are no-data: excluded from the sum
    // AND the count, so `n` always names how many values the
    // mean actually averages. An overflowed mean of finite
    // huge values renders null via `fmt_num`, never inf.
    let finite: Vec<f64> = values.iter().copied().filter(|v| v.is_finite()).collect();
    let mean = (!finite.is_empty()).then_some(finite.iter().sum::<f64>() / finite.len() as f64);
    format!("{{\"n\":{},\"mean\":{}}}", finite.len(), opt_num(mean))
}

fn population_variance(values: &[f64]) -> Option<f64> {
    let finite: Vec<f64> = values.iter().copied().filter(|v| v.is_finite()).collect();
    if finite.is_empty() {
        return None;
    }
    let mean = finite.iter().sum::<f64>() / finite.len() as f64;
    let variance =
        finite.iter().map(|v| (v - mean) * (v - mean)).sum::<f64>() / finite.len() as f64;
    variance.is_finite().then_some(variance)
}

/// Sort key ordering numeric strings numerically, other
/// strings alphabetically after them, `"unknown"` last.
fn key_order(key: &str) -> (u8, f64, String) {
    if key == "unknown" {
        (2, 0.0, key.to_string())
    } else if let Some(n) = key.parse::<f64>().ok().filter(|n| n.is_finite()) {
        // "NaN"/"inf" parse as f64 but are not numeric keys:
        // a NaN sort key makes the comparator inconsistent
        // (NaN == 1 and NaN == 2 while 1 < 2).
        (0, n, String::new())
    } else {
        (1, 0.0, key.to_string())
    }
}

fn group_rows(rows: &[Row], key: impl Fn(&Row) -> String) -> Vec<(String, Vec<&Row>)> {
    let mut map: BTreeMap<String, Vec<&Row>> = BTreeMap::new();
    for row in rows {
        map.entry(key(row)).or_default().push(row);
    }
    let mut groups: Vec<(String, Vec<&Row>)> = map.into_iter().collect();
    groups.sort_by(|a, b| {
        key_order(&a.0)
            .partial_cmp(&key_order(&b.0))
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    groups
}

fn passes(rows: &[&Row]) -> usize {
    rows.iter().filter(|r| r.strict()).count()
}

// ---------------------------------------------------------------------------
// Sections
// ---------------------------------------------------------------------------

fn repeatability_json(rows: &[Row]) -> String {
    let groups = group_rows(rows, |r| r.id.clone());
    let repeated: Vec<&(String, Vec<&Row>)> = groups.iter().filter(|(_, g)| g.len() >= 2).collect();
    let repeated_rows: usize = repeated.iter().map(|(_, g)| g.len()).sum();
    let mut agree_ids = 0usize;
    let mut pair_total = 0usize;
    let mut pair_agree = 0usize;
    let mut verdict_variances: Vec<f64> = Vec::new();
    let mut content_variances: Vec<f64> = Vec::new();
    let mut details: Vec<String> = Vec::new();
    for (id, group) in &repeated {
        let verdicts: Vec<f64> = group.iter().map(|r| r.verdict).collect();
        let contents: Vec<f64> = group.iter().filter_map(|r| r.content_error_rate).collect();
        let agreement = verdicts.iter().all(|v| *v == verdicts[0]);
        if agreement {
            agree_ids += 1;
        }
        for i in 0..verdicts.len() {
            for j in (i + 1)..verdicts.len() {
                pair_total += 1;
                if verdicts[i] == verdicts[j] {
                    pair_agree += 1;
                }
            }
        }
        let variance = population_variance(&verdicts).unwrap_or(0.0);
        verdict_variances.push(variance);
        let content_variance = if contents.len() >= 2 {
            let v = population_variance(&contents);
            if let Some(v) = v {
                content_variances.push(v);
            }
            v
        } else {
            None
        };
        let attempts: Vec<String> = group.iter().map(|r| value_json(&r.attempt)).collect();
        details.push(format!(
            "{{\"id\":{},\"attempts\":[{}],\"n\":{},\"passes\":{},\"rate\":{},\"agreement\":{},\"verdict_variance\":{},\"content_error_variance\":{}}}",
            engine_core::json_str(id),
            attempts.join(","),
            group.len(),
            passes(group),
            fmt_num(passes(group) as f64 / group.len() as f64),
            agreement,
            fmt_num(variance),
            opt_num(content_variance)
        ));
    }
    let mean_of = |xs: &[f64]| (!xs.is_empty()).then_some(xs.iter().sum::<f64>() / xs.len() as f64);
    format!(
        "{{\"repeated_ids\":{},\"repeated_rows\":{},\"singleton_ids\":{},\"flip_ids\":{},\"agreement_rate\":{},\"pairwise_agreement_rate\":{},\"mean_verdict_variance\":{},\"max_verdict_variance\":{},\"mean_content_error_variance\":{},\"by_id\":[{}]}}",
        repeated.len(),
        repeated_rows,
        groups.len() - repeated.len(),
        repeated.len() - agree_ids,
        opt_num((!repeated.is_empty())
            .then_some(agree_ids as f64 / repeated.len() as f64)),
        opt_num((pair_total > 0).then_some(pair_agree as f64 / pair_total as f64)),
        opt_num(mean_of(&verdict_variances)),
        opt_num(verdict_variances.iter().copied().reduce(f64::max)),
        opt_num(mean_of(&content_variances)),
        details.join(",")
    )
}

fn bands_json(rows: &[Row], key: impl Fn(&Row) -> String) -> String {
    let groups = group_rows(rows, key);
    let mut counts = [0usize; 4]; // easy, medium, hard, extreme
    let mut entries: Vec<String> = Vec::new();
    for (name, group) in &groups {
        let n = group.len();
        let p = passes(group);
        let rate = p as f64 / n as f64;
        let band = difficulty_band(rate);
        // "no_data" (non-finite rate) is counted in no band:
        // it must not inflate "extreme".
        if let Some(slot) = match band {
            "easy" => Some(0),
            "medium" => Some(1),
            "hard" => Some(2),
            "extreme" => Some(3),
            _ => None,
        } {
            counts[slot] += 1;
        }
        entries.push(format!(
            "{{\"key\":{},\"n\":{},\"passes\":{},\"rate\":{},\"band\":{},\"wilson95\":{},{}}}",
            engine_core::json_str(name),
            n,
            p,
            fmt_num(rate),
            engine_core::json_str(band),
            wilson_json(p, n),
            coverage_json(p, n)
        ));
    }
    format!(
        "{{\"groups\":[{}],\"band_counts\":{{\"easy\":{},\"medium\":{},\"hard\":{},\"extreme\":{}}}}}",
        entries.join(","),
        counts[0],
        counts[1],
        counts[2],
        counts[3]
    )
}

fn noise_dose_json(rows: &[Row]) -> String {
    let dosed: Vec<Row> = rows
        .iter()
        .filter(|r| r.density.is_some())
        .cloned()
        .collect();
    if dosed.is_empty() {
        return "{\"status\":\"no_data\",\"reason\":\"no scored rows carry a density\",\"points\":[],\"area_by_level\":[]}"
            .to_string();
    }
    // Group by (level, density); level "unknown" when absent.
    let by_level = group_rows(&dosed, |r| {
        r.level.clone().unwrap_or_else(|| "unknown".to_string())
    });
    let mut points: Vec<String> = Vec::new();
    let mut areas: Vec<String> = Vec::new();
    for (level, level_rows) in &by_level {
        let level_owned: Vec<Row> = level_rows.iter().map(|r| (*r).clone()).collect();
        let by_density = group_rows(&level_owned, |r| r.density.clone().unwrap_or_default());
        // (density value, rate) for the trapezoidal area.
        let mut curve: Vec<(f64, f64)> = Vec::new();
        let mut cumulative = 0.0f64;
        let mut previous: Option<(f64, f64)> = None;
        for (density, group) in &by_density {
            let n = group.len();
            let p = passes(group);
            let rate = p as f64 / n as f64;
            let density_value = density.parse::<f64>().ok().filter(|d| d.is_finite());
            let segment = match (previous, density_value) {
                (Some((pd, pr)), Some(d)) => Some((d - pd) * (rate + pr) / 2.0),
                _ => None,
            };
            if let (Some(d), Some(seg)) = (density_value, segment) {
                cumulative += seg;
                curve.push((d, rate));
            } else if let Some(d) = density_value {
                curve.push((d, rate));
            }
            previous = density_value.map(|d| (d, rate)).or(previous);
            points.push(format!(
                "{{\"density\":{},\"level\":{},\"n\":{},\"passes\":{},\"rate\":{},\"wilson95\":{},{},\"area_segment_from_previous\":{},\"cumulative_area\":{}}}",
                value_json(&Some(density.clone())),
                value_json(&Some(level.clone())),
                n,
                p,
                fmt_num(rate),
                wilson_json(p, n),
                coverage_json(p, n),
                opt_num(segment),
                if density_value.is_some() {
                    fmt_num(cumulative)
                } else {
                    "null".to_string()
                }
            ));
        }
        let (area, normalised, dmin, dmax) = if curve.len() >= 2 {
            let span = curve[curve.len() - 1].0 - curve[0].0;
            (
                Some(cumulative),
                (span > 0.0).then_some(cumulative / span),
                Some(curve[0].0),
                Some(curve[curve.len() - 1].0),
            )
        } else if curve.len() == 1 {
            // One dose point: raw area is 0 by definition, the
            // normalised area is that point's rate.
            (
                Some(0.0),
                Some(curve[0].1),
                Some(curve[0].0),
                Some(curve[0].0),
            )
        } else {
            (None, None, None, None)
        };
        areas.push(format!(
            "{{\"level\":{},\"points\":{},\"density_min\":{},\"density_max\":{},\"area\":{},\"normalized_area\":{}}}",
            value_json(&Some(level.clone())),
            by_density.len(),
            opt_num(dmin),
            opt_num(dmax),
            opt_num(area),
            opt_num(normalised)
        ));
    }
    format!(
        "{{\"status\":\"ok\",\"points\":[{}],\"area_by_level\":[{}]}}",
        points.join(","),
        areas.join(",")
    )
}

fn read_pareto_json(rows: &[Row]) -> String {
    let read_rows: Vec<&Row> = rows.iter().filter(|r| r.read_shaped).collect();
    let excluded_incorrect = read_rows.iter().filter(|r| !r.strict()).count();
    let mut eligible: Vec<&Row> = read_rows
        .iter()
        .copied()
        .filter(|r| r.strict() && r.model_length.is_some() && r.economy.is_some())
        .collect();
    let excluded_missing = read_rows
        .iter()
        .filter(|r| r.strict() && (r.model_length.is_none() || r.economy.is_none()))
        .count();
    if eligible.is_empty() {
        return format!(
            "{{\"status\":\"no_data\",\"reason\":\"no verdict=1 READ rows with model_length and economy\",\"gated_n\":0,\"excluded_incorrect\":{},\"excluded_missing_lengths\":{},\"frontier\":[]}}",
            excluded_incorrect, excluded_missing
        );
    }
    // Nondominated under (minimise model_length, maximise
    // economy): scan by length; a point survives iff its
    // economy beats every shorter point's economy and ties
    // the best economy at its own length. Identical points
    // do not dominate each other and all survive.
    eligible.sort_by(|a, b| {
        a.model_length
            .partial_cmp(&b.model_length)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then(
                b.economy
                    .partial_cmp(&a.economy)
                    .unwrap_or(std::cmp::Ordering::Equal),
            )
            .then(a.id.cmp(&b.id))
    });
    let mut frontier: Vec<&Row> = Vec::new();
    let mut best_shorter = f64::NEG_INFINITY;
    let mut i = 0;
    while i < eligible.len() {
        let length = eligible[i].model_length.unwrap_or(0.0);
        let mut j = i;
        while j < eligible.len() && eligible[j].model_length == Some(length) {
            j += 1;
        }
        let group_best = eligible[i].economy.unwrap_or(0.0); // sorted desc
        if group_best > best_shorter {
            frontier.extend(
                eligible[i..j]
                    .iter()
                    .copied()
                    .filter(|r| r.economy == Some(group_best)),
            );
        }
        best_shorter = best_shorter.max(group_best);
        i = j;
    }
    let entries: Vec<String> = frontier
        .iter()
        .map(|r| {
            format!(
                "{{\"id\":{},\"attempt\":{},\"model_length\":{},\"canonical_length\":{},\"economy\":{}}}",
                engine_core::json_str(&r.id),
                value_json(&r.attempt),
                opt_num(r.model_length),
                opt_num(r.canonical_length),
                opt_num(r.economy)
            )
        })
        .collect();
    format!(
        "{{\"status\":\"ok\",\"gated_n\":{},\"excluded_incorrect\":{},\"excluded_missing_lengths\":{},\"dominated_n\":{},\"frontier\":[{}]}}",
        eligible.len(),
        excluded_incorrect,
        excluded_missing,
        eligible.len() - frontier.len(),
        entries.join(",")
    )
}

fn cross_lingual_json(rows: &[Row]) -> String {
    let language_rows: Vec<&Row> = rows.iter().filter(|r| r.language.is_some()).collect();
    let pair_rows: Vec<&Row> = rows.iter().filter(|r| r.pair_id.is_some()).collect();
    let by_language = group_rows(rows, |r| {
        r.language.clone().unwrap_or_else(|| "unknown".to_string())
    });
    let language_summary: Vec<String> = by_language
        .iter()
        .filter(|(name, _)| name != "unknown")
        .map(|(name, group)| {
            format!(
                "{{\"language\":{},\"strict\":{}}}",
                engine_core::json_str(name),
                rate_json(passes(group), group.len())
            )
        })
        .collect();
    let no_data = |reason: &str| {
        format!(
            "{{\"status\":\"no_data\",\"reason\":{},\"language_rows\":{},\"pair_id_rows\":{},\"paired_groups\":0,\"by_language\":[{}]}}",
            engine_core::json_str(reason),
            language_rows.len(),
            pair_rows.len(),
            language_summary.join(",")
        )
    };
    if language_rows.is_empty() && pair_rows.is_empty() {
        return no_data("no scored rows carry language or pair_id fields");
    }
    if language_rows.is_empty() {
        return no_data("pair_id present but no scored rows carry a language");
    }
    if pair_rows.is_empty() {
        return no_data("language present but no scored rows carry a pair_id to pair on");
    }
    let paired: Vec<Row> = rows
        .iter()
        .filter(|r| r.language.is_some() && r.pair_id.is_some())
        .cloned()
        .collect();
    let by_pair = group_rows(&paired, |r| r.pair_id.clone().unwrap_or_default());
    let mut pair_entries: Vec<String> = Vec::new();
    let mut agree = 0usize;
    let mut abs_deltas: Vec<f64> = Vec::new();
    let mut signed_deltas: Vec<f64> = Vec::new();
    let mut content_abs_deltas: Vec<f64> = Vec::new();
    for (pair_id, group) in &by_pair {
        let group_owned: Vec<Row> = group.iter().map(|r| (*r).clone()).collect();
        let by_lang = group_rows(&group_owned, |r| r.language.clone().unwrap_or_default());
        if by_lang.len() < 2 {
            continue; // incomplete pair: not evidence either way
        }
        let rates: Vec<f64> = by_lang
            .iter()
            .map(|(_, g)| passes(g) as f64 / g.len() as f64)
            .collect();
        // Exact rational agreement of language strict rates.
        let (p0, n0) = (passes(&by_lang[0].1), by_lang[0].1.len());
        let agreement = by_lang.iter().all(|(_, g)| passes(g) * n0 == p0 * g.len());
        if agreement {
            agree += 1;
        }
        let abs_delta = rates.iter().copied().reduce(f64::max).unwrap_or(0.0)
            - rates.iter().copied().reduce(f64::min).unwrap_or(0.0);
        abs_deltas.push(abs_delta);
        let signed = if by_lang.len() == 2 {
            // Alphabetical language order, stated in the pair
            // entry, so the sign is reproducible.
            let d = rates[1] - rates[0];
            signed_deltas.push(d);
            Some(d)
        } else {
            None
        };
        let content_means: Vec<Option<f64>> = by_lang
            .iter()
            .map(|(_, g)| {
                let xs: Vec<f64> = g.iter().filter_map(|r| r.content_error_rate).collect();
                (!xs.is_empty()).then_some(xs.iter().sum::<f64>() / xs.len() as f64)
            })
            .collect();
        let content_abs = if content_means.iter().all(|m| m.is_some()) {
            let xs: Vec<f64> = content_means.iter().filter_map(|m| *m).collect();
            let d = xs.iter().copied().reduce(f64::max).unwrap_or(0.0)
                - xs.iter().copied().reduce(f64::min).unwrap_or(0.0);
            content_abs_deltas.push(d);
            Some(d)
        } else {
            None
        };
        let languages: Vec<String> = by_lang
            .iter()
            .zip(&content_means)
            .map(|((name, g), content)| {
                format!(
                    "{{\"language\":{},\"n\":{},\"passes\":{},\"rate\":{},\"mean_content_error_rate\":{}}}",
                    engine_core::json_str(name),
                    g.len(),
                    passes(g),
                    fmt_num(passes(g) as f64 / g.len() as f64),
                    opt_num(*content)
                )
            })
            .collect();
        pair_entries.push(format!(
            "{{\"pair_id\":{},\"languages\":[{}],\"agreement\":{},\"delta\":{},\"abs_delta\":{},\"content_abs_delta\":{}}}",
            engine_core::json_str(pair_id),
            languages.join(","),
            agreement,
            opt_num(signed),
            fmt_num(abs_delta),
            opt_num(content_abs)
        ));
    }
    if pair_entries.is_empty() {
        return no_data("language and pair_id present but no pair_id has two or more languages");
    }
    let mean_of = |xs: &[f64]| (!xs.is_empty()).then_some(xs.iter().sum::<f64>() / xs.len() as f64);
    format!(
        "{{\"status\":\"ok\",\"language_rows\":{},\"pair_id_rows\":{},\"paired_groups\":{},\"agreement_rate\":{},\"mean_abs_delta\":{},\"mean_signed_delta\":{},\"signed_delta_pairs\":{},\"mean_content_abs_delta\":{},\"by_language\":[{}],\"pairs\":[{}]}}",
        language_rows.len(),
        pair_rows.len(),
        pair_entries.len(),
        fmt_num(agree as f64 / pair_entries.len() as f64),
        opt_num(mean_of(&abs_deltas)),
        opt_num(mean_of(&signed_deltas)),
        signed_deltas.len(),
        opt_num(mean_of(&content_abs_deltas)),
        language_summary.join(","),
        pair_entries.join(",")
    )
}

/// Anytime-valid e-process reporting beside the intervals.
///
/// One stream per label (strict verdicts in supplied,
/// deduplicated row order) and one per family (that
/// family's rows in supplied order), each a Bernoulli
/// likelihood-ratio process against the declared null
/// `p <= STRICT_NULL_P0` with design alternative
/// `STRICT_DESIGN_P1` (factors 1.4 / 0.6). The ever-crossed
/// test and anytime p-value are valid under any
/// peeking/stopping rule (Ville); e-BH across family
/// streams controls FDR under arbitrary dependence,
/// using final (stopped-at-end-of-supplied-rows) values,
/// never maxima.
///
/// Gating is honest and closed: every stream here carries
/// `PremiseStatus::DeclaredUndischarged`. The rows alone do
/// not discharge the per-stream factor premise
/// (`E[factor | past] <= 1` under the null, given the
/// task-generation process, stream order and stopping
/// rule), so `headline_eligible` is always `false` in this
/// report and the section is `diagnostic_only`. A future
/// headline use must discharge the premise per stream
/// first; a large E alone never gates anything. The
/// strict rate and its intervals are unchanged.
fn eprocess_stream(rows: &[&Row]) -> EProcess {
    let mut e = EProcess::strict_verdict();
    for row in rows {
        // Bernoulli process + bool outcome cannot refuse.
        let fed = e.update_bernoulli(row.strict());
        debug_assert!(fed);
    }
    e
}

fn eprocess_stream_json(e: &EProcess) -> String {
    let report = e.report(PremiseStatus::DeclaredUndischarged);
    // e_value renders null on overflow; log_e beside it
    // always carries the magnitude. Empty stream: E = 1
    // by definition (no evidence), n = 0 names it.
    format!(
        "{{\"n\":{},\"passes\":{},\"log_e\":{},\"e_value\":{},\"max_log_e\":{},\"anytime_p\":{},\"alpha\":{},\"rejected\":{},\"premise_status\":{},\"headline_eligible\":{}}}",
        report.n,
        report.passes,
        fmt_num(report.log_value),
        fmt_num(report.value),
        fmt_num(report.max_log_value),
        fmt_num(report.anytime_p),
        fmt_num(report.alpha),
        report.rejected,
        engine_core::json_str(report.premise.as_str()),
        report.headline_eligible
    )
}

fn eprocess_json(rows: &[Row]) -> String {
    let all: Vec<&Row> = rows.iter().collect();
    let overall = eprocess_stream(&all);
    let families = group_rows(rows, |r| r.family.clone());
    let family_processes: Vec<EProcess> =
        families.iter().map(|(_, g)| eprocess_stream(g)).collect();
    // e-BH inputs are final e-values. A final value that
    // overflowed f64 is capped at the largest finite f64
    // for ranking only (log_e in the entry is exact); the
    // cap can only matter when E is astronomically past
    // every threshold, never near a boundary.
    let evals: Vec<f64> = family_processes
        .iter()
        .map(|e| e.value().min(f64::MAX))
        .collect();
    let rejected = e_bh(&evals, EBH_ALPHA).unwrap_or_else(|| vec![false; evals.len()]);
    let family_entries: Vec<String> = families
        .iter()
        .zip(&family_processes)
        .zip(&rejected)
        .map(|(((name, _), e), &rej)| {
            format!(
                "{{\"family\":{},\"stream\":{},\"e_bh_rejected\":{}}}",
                engine_core::json_str(name),
                eprocess_stream_json(e),
                rej
            )
        })
        .collect();
    let rejected_families: Vec<String> = families
        .iter()
        .zip(&rejected)
        .filter(|(_, &rej)| rej)
        .map(|((name, _), _)| engine_core::json_str(name))
        .collect();
    format!(
        "{{\"status\":\"diagnostic_only\",\"headline_gate\":\"closed_until_premise_discharged_per_stream\",\"null\":\"per-task strict-pass probability <= {} conditional on the past\",\"design_p1\":{},\"factor_success\":{},\"factor_failure\":{},\"stream_order\":\"supplied deduplicated row order\",\"premise_per_stream\":\"E[factor | past] <= 1 under the declared null given task generation, order and stopping rule; declared here, not discharged by replayed rows\",\"overall\":{},\"by_family\":[{}],\"e_bh_across_families\":{{\"alpha\":{},\"k\":{},\"rejected_families\":[{}],\"inputs\":\"final e-values (never maxima, never peeked p-values); FDR <= alpha under arbitrary dependence if each null stream premise holds\"}}}}",
        fmt_num(STRICT_NULL_P0),
        fmt_num(STRICT_DESIGN_P1),
        // Snap float dust (0.6000000000000001) in the
        // declared factors; the process itself uses the
        // exact ratios in log space.
        fmt_num((STRICT_DESIGN_P1 / STRICT_NULL_P0 * 1e12).round() / 1e12),
        fmt_num(((1.0 - STRICT_DESIGN_P1) / (1.0 - STRICT_NULL_P0) * 1e12).round() / 1e12),
        eprocess_stream_json(&overall),
        family_entries.join(","),
        fmt_num(EBH_ALPHA),
        families.len(),
        rejected_families.join(",")
    )
}

/// Cluster-robust correction beside the strict intervals
/// and the e-process section: families are the clusters
/// (tasks in one family share rule/skeleton, so outcomes
/// within a family are plausibly correlated and per-task
/// intervals overstate precision by about DEFF). Reports
/// the ANOVA ICC estimate from these rows (raw and clamped),
/// Kish DEFF, effective n, the task-weighted sandwich SE,
/// and the cluster-t interval with its width ratio vs the
/// naive per-task Wald width.
///
/// Gating is honest and closed, same pattern as
/// `eprocess_json`: premise `DeclaredUndischarged`, because
/// replayed rows do not discharge the cluster premises
/// (family is the right unit, clusters independent, no
/// global shock — provider/day/format — shared across
/// families, which clustering does not fix; refuted in
/// `lean/ClusterRobust.lean`). `headline_eligible` is
/// always `false` here and the headline ruler is unchanged.
/// Estimand is task-weighted; the unweighted cluster mean
/// is shown only to expose informative cluster size.
fn cluster_robust_json(rows: &[Row]) -> String {
    let families = group_rows(rows, |r| r.family.clone());
    let counts: Vec<ClusterCount> = families
        .iter()
        .map(|(_, g)| ClusterCount {
            passes: passes(g),
            n: g.len(),
        })
        .collect();
    let report = cluster_report(&counts, ClusterPremise::DeclaredUndischarged);
    let by_family: Vec<String> = families
        .iter()
        .map(|(name, g)| {
            format!(
                "{{\"family\":{},\"n\":{},\"passes\":{},\"rate\":{}}}",
                engine_core::json_str(name),
                g.len(),
                passes(g),
                opt_num(Some(passes(g) as f64 / g.len() as f64))
            )
        })
        .collect();
    match report {
        None => format!(
            "{{\"status\":\"no_data\",\"headline_gate\":\"closed_until_cluster_premise_discharged\",\"cluster_unit\":\"family\",\"clusters\":0,\"n\":0,\"icc\":null,\"deff\":null,\"n_eff\":null,\"cluster_t95\":null,\"premise_status\":\"declared_undischarged\",\"headline_eligible\":false,\"by_family\":[{}]}}",
            by_family.join(",")
        ),
        Some(r) => {
            let interval = match r.cluster_t_interval {
                Some((low, high)) => format!(
                    "{{\"low\":{},\"high\":{},\"df\":{},\"t_crit\":{},\"alpha\":{}}}",
                    fmt_num(low),
                    fmt_num(high),
                    r.clusters - 1,
                    opt_num(r.t_crit),
                    fmt_num(CLUSTER_ALPHA)
                ),
                None => "null".to_string(),
            };
            format!(
                "{{\"status\":\"diagnostic_only\",\"headline_gate\":\"closed_until_cluster_premise_discharged\",\"cluster_unit\":\"family\",\"estimand\":\"task_weighted_strict_rate\",\"premise\":\"families are the right cluster unit, clusters independent, no global shock (provider/day/format) shared across families; declared here, not discharged by replayed rows (lean/ClusterRobust.lean)\",\"clusters\":{},\"n\":{},\"passes\":{},\"rate\":{},\"unweighted_cluster_mean\":{},\"cluster_size\":{{\"min\":{},\"max\":{},\"mean\":{}}},\"icc\":{},\"icc_clamped\":{},\"m0\":{},\"deff\":{},\"n_eff\":{},\"naive_se\":{},\"cluster_se\":{},\"cluster_t95\":{},\"width_ratio_vs_naive\":{},\"few_clusters\":{},\"premise_status\":{},\"headline_eligible\":{},\"by_family\":[{}]}}",
                r.clusters,
                r.n,
                r.passes,
                fmt_num(r.rate),
                fmt_num(r.unweighted_cluster_mean),
                r.cluster_size_min,
                r.cluster_size_max,
                fmt_num(r.cluster_size_mean),
                opt_num(r.icc),
                opt_num(r.icc_clamped),
                opt_num(r.m0),
                opt_num(r.deff),
                opt_num(r.n_eff),
                fmt_num(r.naive_se),
                opt_num(r.cluster_se),
                interval,
                opt_num(r.width_ratio),
                r.few_clusters,
                engine_core::json_str(r.premise.as_str()),
                r.headline_eligible,
                by_family.join(",")
            )
        }
    }
}

/// Per-branch cluster correction beside the uniform pooled
/// one: branch = track, clusters = families within the
/// track, each branch with its own rho/DEFF/n_eff/SE.
/// Measured binary rho was concentrated in one branch
/// (crosslingual 0.5562 vs pooled 0.0674 at mu = 0.5715,
/// one mu point), so a uniform rho understates that
/// branch's DEFF >4x at m = 12 while the pooled sandwich
/// SE stays consistent — the differential fields
/// (`rho_spread`, `se_ratio_vs_uniform`, uniform rho/DEFF)
/// show both facts instead of hiding either. A track with
/// one family has unidentified rho/SE: combined fields are
/// null (no data), never repaired by assuming rho = 0.
/// Same closed gate: `DeclaredUndischarged`, headline
/// eligible always false, headline ruler unchanged.
fn cluster_by_branch_json(rows: &[Row]) -> String {
    let tracks = group_rows(rows, |r| r.track.clone());
    let owned: Vec<(String, Vec<ClusterCount>)> = tracks
        .iter()
        .map(|(name, g)| {
            let mut fams: BTreeMap<&str, Vec<&Row>> = BTreeMap::new();
            for r in g {
                fams.entry(r.family.as_str()).or_default().push(r);
            }
            let counts = fams
                .values()
                .map(|fg| ClusterCount {
                    passes: passes(fg),
                    n: fg.len(),
                })
                .collect();
            (name.clone(), counts)
        })
        .collect();
    let inputs: Vec<BranchInput> = owned
        .iter()
        .map(|(name, counts)| BranchInput {
            name,
            clusters: counts,
        })
        .collect();
    let report = branch_cluster_report(&inputs, ClusterPremise::DeclaredUndischarged);
    match report {
        None => "{\"status\":\"no_data\",\"headline_gate\":\"closed_until_cluster_premise_discharged\",\"branch_unit\":\"track\",\"cluster_unit\":\"family_within_track\",\"branches\":[],\"combined_se\":null,\"combined_t95\":null,\"headline_eligible\":false}".to_string(),
        Some(r) => {
            let branches: Vec<String> = r
                .branches
                .iter()
                .map(|b| {
                    format!(
                        "{{\"branch\":{},\"weight\":{},\"clusters\":{},\"n\":{},\"passes\":{},\"rate\":{},\"icc\":{},\"icc_clamped\":{},\"deff\":{},\"n_eff\":{},\"cluster_se\":{},\"few_clusters\":{}}}",
                        engine_core::json_str(&b.name),
                        fmt_num(b.weight),
                        b.report.clusters,
                        b.report.n,
                        b.report.passes,
                        fmt_num(b.report.rate),
                        opt_num(b.report.icc),
                        opt_num(b.report.icc_clamped),
                        opt_num(b.report.deff),
                        opt_num(b.report.n_eff),
                        opt_num(b.report.cluster_se),
                        b.report.few_clusters
                    )
                })
                .collect();
            let interval = match r.combined_interval {
                Some((low, high)) => format!(
                    "{{\"low\":{},\"high\":{},\"df\":{},\"satterthwaite_df\":{},\"t_crit\":{},\"alpha\":{}}}",
                    fmt_num(low),
                    fmt_num(high),
                    r.df_used.map(|d| d.to_string()).unwrap_or_else(|| "null".to_string()),
                    opt_num(r.satterthwaite_df),
                    opt_num(r.t_crit),
                    fmt_num(CLUSTER_ALPHA)
                ),
                None => "null".to_string(),
            };
            format!(
                "{{\"status\":\"diagnostic_only\",\"headline_gate\":\"closed_until_cluster_premise_discharged\",\"branch_unit\":\"track\",\"cluster_unit\":\"family_within_track\",\"estimand\":\"task_weighted_strict_rate\",\"premise\":\"branches independent, families the right cluster unit within branch, no global shock across branches/families; declared here, not discharged by replayed rows (lean/ClusterBranch.lean)\",\"branches\":[{}],\"clusters\":{},\"n\":{},\"passes\":{},\"rate\":{},\"naive_se\":{},\"combined_se\":{},\"combined_t95\":{},\"deff_combined\":{},\"n_eff_combined\":{},\"uniform_icc\":{},\"uniform_deff\":{},\"uniform_n_eff\":{},\"rho_spread\":{},\"rho_max_branch\":{},\"rho_max\":{},\"se_ratio_vs_uniform\":{},\"branches_undefined_se\":{},\"branches_undefined_rho\":{},\"premise_status\":{},\"headline_eligible\":{}}}",
                branches.join(","),
                r.clusters,
                r.n,
                r.passes,
                fmt_num(r.rate),
                fmt_num(r.naive_se),
                opt_num(r.combined_se),
                interval,
                opt_num(r.deff_combined),
                opt_num(r.n_eff_combined),
                opt_num(r.uniform.icc),
                opt_num(r.uniform.deff),
                opt_num(r.uniform.n_eff),
                opt_num(r.rho_spread),
                r.rho_max_branch
                    .as_deref()
                    .map(engine_core::json_str)
                    .unwrap_or_else(|| "null".to_string()),
                opt_num(r.rho_max),
                opt_num(r.se_ratio_vs_uniform),
                r.branches_undefined_se,
                r.branches_undefined_rho,
                engine_core::json_str(r.premise.as_str()),
                r.headline_eligible
            )
        }
    }
}

/// e-BH across labels' overall streams (arbitrary
/// dependence between labels is exactly what e-BH
/// licenses). Same closed headline gate as `eprocess_json`.
fn eprocess_e_bh_across_labels_json(analyses: &[LabelAnalysis]) -> String {
    let processes: Vec<EProcess> = analyses
        .iter()
        .map(|a| eprocess_stream(&a.rows.iter().collect::<Vec<_>>()))
        .collect();
    let evals: Vec<f64> = processes.iter().map(|e| e.value().min(f64::MAX)).collect();
    let rejected = e_bh(&evals, EBH_ALPHA).unwrap_or_else(|| vec![false; evals.len()]);
    let entries: Vec<String> = analyses
        .iter()
        .zip(&processes)
        .zip(&rejected)
        .map(|((a, e), &rej)| {
            format!(
                "{{\"label\":{},\"log_e\":{},\"e_value\":{},\"anytime_p\":{},\"e_bh_rejected\":{},\"headline_eligible\":false}}",
                engine_core::json_str(&a.label),
                fmt_num(e.log_value()),
                fmt_num(e.value()),
                fmt_num(e.anytime_p()),
                rej
            )
        })
        .collect();
    format!(
        "{{\"status\":\"diagnostic_only\",\"headline_gate\":\"closed_until_premise_discharged_per_stream\",\"alpha\":{},\"k\":{},\"entries\":[{}]}}",
        fmt_num(EBH_ALPHA),
        analyses.len(),
        entries.join(",")
    )
}

fn label_json(a: &LabelAnalysis) -> String {
    let rows = &a.rows;
    let collect = |f: fn(&Row) -> Option<f64>| -> Vec<f64> { rows.iter().filter_map(f).collect() };
    format!(
        "{{\"label\":{},\"rows\":{{\"total\":{},\"scored_raw\":{},\"scored\":{},\"duplicates_collapsed\":{},\"partial\":{},\"error\":{},\"unscored\":{},\"partial_or_error\":{}}},\"strict\":{},\"eprocess\":{},\"cluster_robust\":{},\"cluster_by_branch\":{},\"content_perfect\":{},\"content_error_rate\":{},\"form_error_rate\":{},\"economy\":{},\"repeatability\":{},\"difficulty_bands\":{{\"by_family\":{},\"by_track\":{},\"by_level\":{}}},\"noise_dose_curve\":{},\"read_pareto_frontier\":{},\"cross_lingual_invariance\":{}}}",
        engine_core::json_str(&a.label),
        a.total_rows,
        a.scored_rows_raw,
        a.scored_rows,
        a.duplicates_collapsed,
        a.partial_rows,
        a.error_rows,
        a.unscored_rows,
        a.partial_or_error_rows,
        rate_json(a.strict_passes(), a.scored_rows),
        eprocess_json(rows),
        cluster_robust_json(rows),
        cluster_by_branch_json(rows),
        rows.iter()
            .filter(|r| r.content_error_rate == Some(0.0))
            .count(),
        mean_json(&collect(|r| r.content_error_rate)),
        mean_json(&collect(|r| r.form_error_rate)),
        mean_json(&collect(|r| r.economy)),
        repeatability_json(rows),
        bands_json(rows, |r| r.family.clone()),
        bands_json(rows, |r| r.track.clone()),
        bands_json(rows, |r| {
            r.level.clone().unwrap_or_else(|| "unknown".to_string())
        }),
        noise_dose_json(rows),
        read_pareto_json(rows),
        cross_lingual_json(rows)
    )
}

/// Render the full offline replay report as one JSON object,
/// labels in input order. Labels whose scored task-id sets
/// differ carry an explicit comparability warning with
/// per-label denominators; unequal denominators are never
/// merged into one headline silently.
pub fn render_json(analyses: &[LabelAnalysis]) -> String {
    let labels: Vec<String> = analyses
        .iter()
        .map(|a| format!("{}:{}", engine_core::json_str(&a.label), label_json(a)))
        .collect();
    let sets: Vec<std::collections::BTreeSet<&str>> = analyses
        .iter()
        .map(|a| a.rows.iter().map(|r| r.id.as_str()).collect())
        .collect();
    let same_set = sets.windows(2).all(|w| w[0] == w[1]);
    let common = match sets.first() {
        None => 0,
        Some(first) => first
            .iter()
            .filter(|id| sets[1..].iter().all(|s| s.contains(*id)))
            .count(),
    };
    let per_label: Vec<String> = analyses
        .iter()
        .zip(&sets)
        .enumerate()
        .map(|(i, (a, set))| {
            let only = set
                .iter()
                .filter(|id| {
                    sets.iter()
                        .enumerate()
                        .all(|(j, s)| j == i || !s.contains(*id))
                })
                .count();
            format!(
                "{{\"label\":{},\"scored_rows\":{},\"scored_tasks\":{},\"only_in_this_label\":{},\"provider_error_rows\":{},\"partial_rows\":{}}}",
                engine_core::json_str(&a.label),
                a.scored_rows,
                set.len(),
                only,
                a.error_rows,
                a.partial_rows
            )
        })
        .collect();
    let comparability = if analyses.is_empty() {
        "{\"status\":\"no_data\",\"same_scored_task_set\":null,\"common_scored_tasks\":0,\"per_label\":[]}".to_string()
    } else {
        format!(
            "{{\"status\":\"{}\",\"same_scored_task_set\":{},\"common_scored_tasks\":{},\"per_label\":[{}],\"warning\":{}}}",
            if same_set { "comparable" } else { "unequal_denominators" },
            same_set,
            common,
            per_label.join(","),
            if same_set {
                "null".to_string()
            } else {
                engine_core::json_str(
                    "scored task sets differ across labels; strict rates have unequal denominators and are not directly comparable as one headline",
                )
            }
        )
    };
    format!(
        "{{\"analysis\":{{\"kind\":\"offline_replay_report\",\"provider_neutral\":true,\"descriptive_only\":true,\"headline_ruler_changed\":false,\"strict_definition\":\"verdict == 1\",\"wilson_z\":{},\"coverage_alpha\":{},\"coverage_intervals\":{{\"methods\":[\"hoeffding95\",\"empirical_bernstein95\"],\"conditional_premise\":\"coverage >= 1-alpha only under independent scores in [0,1] with fixed non-adaptive n and statistic; the exponential tail bound is a declared premise (lean/CoverageIntervals.lean conditional_coverage), not proved in core Lean; dependence or adaptive selection destroys coverage (proved counterexamples, coverage exactly 0)\"}},\"eprocess\":{{\"methods\":[\"bernoulli_e_process\",\"e_bh\"],\"alpha\":{},\"e_bh_alpha\":{},\"status\":\"diagnostic_only\",\"headline_gate\":\"closed_until_premise_discharged_per_stream\",\"premise_per_stream\":\"anytime validity and e-BH FDR hold only if E[factor | past] <= 1 under the declared null for that stream (task generation, order, stopping rule); replayed rows declare but do not discharge this premise, so no e-value here gates a headline claim (lean/EProcess.lean)\"}},\"cluster_robust\":{{\"methods\":[\"anova_icc\",\"kish_deff\",\"effective_n\",\"cluster_t\"],\"cluster_unit\":\"family\",\"alpha\":{},\"status\":\"diagnostic_only\",\"headline_gate\":\"closed_until_cluster_premise_discharged\",\"premise\":\"ICC/DEFF/n_eff and the cluster-t interval describe these rows grouped by family; coverage needs families as the right unit, independent clusters and no global shock across families, declared not discharged by replay, so nothing here gates a headline claim (lean/ClusterRobust.lean)\"}},\"cluster_by_branch\":{{\"methods\":[\"per_branch_anova_icc\",\"per_branch_kish_deff\",\"satterthwaite_combined_t\"],\"branch_unit\":\"track\",\"cluster_unit\":\"family_within_track\",\"alpha\":{},\"status\":\"diagnostic_only\",\"headline_gate\":\"closed_until_cluster_premise_discharged\",\"premise\":\"per-branch rho/DEFF/n_eff beside the uniform pooled correction; combined variance assumes branch independence, declared not discharged by replay, so nothing here gates a headline claim (lean/ClusterBranch.lean)\"}},\"difficulty_bands\":{{\"easy\":\">=0.8\",\"medium\":\">=0.5\",\"hard\":\">=0.2\",\"extreme\":\"<0.2\"}}}},\"comparability\":{},\"eprocess_e_bh_across_labels\":{},\"labels\":{{{}}}}}",
        fmt_num(WILSON_Z_95),
        fmt_num(COVERAGE_ALPHA),
        fmt_num(EPROCESS_ALPHA),
        fmt_num(EBH_ALPHA),
        fmt_num(CLUSTER_ALPHA),
        fmt_num(CLUSTER_ALPHA),
        comparability,
        eprocess_e_bh_across_labels_json(analyses),
        labels.join(",")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn analyse(text: &str) -> LabelAnalysis {
        analyze_jsonl("m", text).unwrap()
    }

    #[test]
    fn wilson_interval_known_values_and_empty() {
        assert_eq!(wilson_interval(0, 0), None);
        let (low, high) = wilson_interval(1, 2).unwrap();
        assert!((low - 0.094_531).abs() < 1e-5, "{low}");
        assert!((high - 0.905_469).abs() < 1e-5, "{high}");
        let (low, high) = wilson_interval(10, 10).unwrap();
        assert!(low > 0.72 && low < 0.73 && high == 1.0, "{low} {high}");
        let (low, high) = wilson_interval(0, 10).unwrap();
        assert!(low == 0.0 && high > 0.27 && high < 0.28, "{low} {high}");
    }

    #[test]
    fn coverage_intervals_known_values_and_none_cases() {
        assert_eq!(hoeffding_interval(0, 0), None);
        assert_eq!(hoeffding_interval(3, 2), None);
        assert_eq!(empirical_bernstein_interval(0, 0), None);
        assert_eq!(empirical_bernstein_interval(1, 1), None);
        assert_eq!(empirical_bernstein_interval(3, 2), None);
        // Anchors from exact-coverage fuzz (fuzz_exact_coverage.py).
        assert!((hoeffding_half_width(100) - 0.135_810_151_574).abs() < 1e-9);
        assert!((hoeffding_half_width(176) - 0.102_370_753_521).abs() < 1e-9);
        assert!((hoeffding_half_width(384) - 0.069_305_327_760).abs() < 1e-9);
        assert!((empirical_bernstein_half_width(50, 100) - 0.223_437_624_825).abs() < 1e-9);
        assert!((empirical_bernstein_half_width(0, 100) - 0.086_943_286_797).abs() < 1e-9);
        assert!((empirical_bernstein_half_width(96, 384) - 0.082_572_069_802).abs() < 1e-9);
        // Boundary: EB half-width at phat=0 is the positive
        // penalty, never 0 (the Wald boundary failure).
        let (low, high) = empirical_bernstein_interval(0, 100).unwrap();
        assert!(low == 0.0 && high > 0.08, "{low} {high}");
        let (low, high) = hoeffding_interval(100, 100).unwrap();
        assert!(high == 1.0 && low > 0.86 && low < 0.87, "{low} {high}");
    }

    #[test]
    fn coverage_intervals_refute_dependence_example() {
        // Perfect dependence, nominal n=100, mu=1/2: realised
        // mean 0 or 1. Both intervals exclude mu, coverage 0 —
        // independence is load-bearing (Lean
        // refute_dependence_not_95). This test pins that the
        // reporter does not silently widen to hide it.
        for passes in [0usize, 100] {
            let (lo, hi) = hoeffding_interval(passes, 100).unwrap();
            assert!(hi < 0.5 || lo > 0.5, "hoeffding {passes}: {lo} {hi}");
            let (lo, hi) = empirical_bernstein_interval(passes, 100).unwrap();
            assert!(hi < 0.5 || lo > 0.5, "eb {passes}: {lo} {hi}");
        }
    }

    #[test]
    fn coverage_intervals_invariant_sweep() {
        // Deterministic LCG sweep: interval inside [0,1],
        // contains the rate, Hoeffding half-width decreasing.
        let mut state: u64 = 0x2026_1223;
        let mut next = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as usize
        };
        for _ in 0..20_000 {
            let n = 2 + next() % 4999;
            let passes = next() % (n + 1);
            let rate = passes as f64 / n as f64;
            for (lo, hi) in [
                hoeffding_interval(passes, n).unwrap(),
                empirical_bernstein_interval(passes, n).unwrap(),
            ] {
                assert!(
                    0.0 <= lo && lo <= rate && rate <= hi && hi <= 1.0,
                    "n={n} passes={passes} [{lo},{hi}] rate={rate}"
                );
            }
            assert!(hoeffding_half_width(n + 1) < hoeffding_half_width(n));
            assert!(empirical_bernstein_half_width(0, n) > 0.0);
        }
    }

    #[test]
    fn coverage_intervals_emitted_with_declared_premise() {
        let a = analyse(SAMPLE);
        let json = render_json(&[a]);
        assert!(json.contains("\"hoeffding95\":{\"low\":"), "{json}");
        assert!(
            json.contains("\"empirical_bernstein95\":{\"low\":"),
            "{json}"
        );
        assert!(json.contains("\"coverage_alpha\":0.05"), "{json}");
        // Conditional premise declared in the output itself.
        assert!(json.contains("declared premise"), "{json}");
        assert!(json.contains("independent"), "{json}");
    }

    #[test]
    fn difficulty_band_thresholds() {
        assert_eq!(difficulty_band(1.0), "easy");
        assert_eq!(difficulty_band(0.8), "easy");
        assert_eq!(difficulty_band(0.799), "medium");
        assert_eq!(difficulty_band(0.5), "medium");
        assert_eq!(difficulty_band(0.499), "hard");
        assert_eq!(difficulty_band(0.2), "hard");
        assert_eq!(difficulty_band(0.199), "extreme");
        assert_eq!(difficulty_band(0.0), "extreme");
    }

    const SAMPLE: &str = "\
{\"id\":\"a\",\"family\":\"symmetry\",\"track\":\"spatial\",\"level\":1,\"attempt\":1,\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0}
{\"id\":\"a\",\"family\":\"symmetry\",\"track\":\"spatial\",\"level\":1,\"attempt\":1,\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0}
{\"id\":\"a\",\"family\":\"symmetry\",\"track\":\"spatial\",\"level\":1,\"attempt\":2,\"verdict\":0,\"content_error_rate\":0.5,\"form_error_rate\":0.25}
{\"id\":\"b\",\"family\":\"tiling\",\"track\":\"spatial\",\"level\":2,\"attempt\":1,\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0}
{\"id\":\"c\",\"family\":\"tiling\",\"error\":\"quota exceeded\",\"verdict\":null}
{\"id\":\"d\",\"family\":\"tiling\",\"reply_verbatim\":\"...\"}
{\"id\":\"e\",\"family\":\"tiling\",\"verdict\":0}
";

    #[test]
    fn dedupe_partial_error_and_strict_accounting() {
        let a = analyse(SAMPLE);
        assert_eq!(a.total_rows, 7);
        assert_eq!(a.scored_rows_raw, 5);
        assert_eq!(a.scored_rows, 4, "identical attempt-1 row collapses");
        assert_eq!(a.duplicates_collapsed, 1);
        assert_eq!(a.error_rows, 1);
        // Raw reply row + scored row missing content error.
        assert_eq!(a.partial_rows, 2);
        assert_eq!(a.unscored_rows, 2);
        assert_eq!(a.partial_or_error_rows, 3);
        assert_eq!(a.strict_passes(), 2);
        assert_eq!(a.strict_rate(), Some(0.5));
        let json = render_json(&[a]);
        assert!(json.contains("\"headline_ruler_changed\":false"), "{json}");
        assert!(json.contains("\"wilson95\":{\"low\":"), "{json}");
        // No language/pair_id anywhere: explicit no_data.
        assert!(
            json.contains("\"cross_lingual_invariance\":{\"status\":\"no_data\""),
            "{json}"
        );
        assert!(
            json.contains("\"noise_dose_curve\":{\"status\":\"no_data\""),
            "{json}"
        );
        assert!(
            json.contains("\"read_pareto_frontier\":{\"status\":\"no_data\""),
            "{json}"
        );
    }

    #[test]
    fn repeatability_variance_and_agreement() {
        let a = analyse(SAMPLE);
        let json = repeatability_json(&a.rows);
        // Only id "a" repeats (attempts 1,2 after dedupe):
        // verdicts [1,0] -> variance 0.25, no agreement.
        assert!(json.contains("\"repeated_ids\":1"), "{json}");
        assert!(json.contains("\"repeated_rows\":2"), "{json}");
        assert!(json.contains("\"flip_ids\":1"), "{json}");
        assert!(json.contains("\"agreement_rate\":0"), "{json}");
        assert!(json.contains("\"pairwise_agreement_rate\":0"), "{json}");
        assert!(json.contains("\"mean_verdict_variance\":0.25"), "{json}");
        assert!(json.contains("\"attempts\":[1,2]"), "{json}");
        // Content errors [0, 0.5] -> variance 0.0625.
        assert!(
            json.contains("\"mean_content_error_variance\":0.0625"),
            "{json}"
        );
    }

    #[test]
    fn bands_by_family_track_level_with_n() {
        let text = "\
{\"id\":\"s1\",\"family\":\"symmetry\",\"track\":\"spatial\",\"level\":1,\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"s2\",\"family\":\"symmetry\",\"track\":\"spatial\",\"level\":1,\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"s3\",\"family\":\"symmetry\",\"track\":\"spatial\",\"level\":1,\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"s4\",\"family\":\"symmetry\",\"track\":\"spatial\",\"level\":1,\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"t1\",\"family\":\"tiling\",\"track\":\"spatial\",\"level\":2,\"verdict\":0,\"content_error_rate\":1}
{\"id\":\"t2\",\"family\":\"tiling\",\"track\":\"spatial\",\"level\":2,\"verdict\":0,\"content_error_rate\":1}
";
        let a = analyse(text);
        let by_family = bands_json(&a.rows, |r| r.family.clone());
        assert!(
            by_family
                .contains("\"key\":\"symmetry\",\"n\":4,\"passes\":4,\"rate\":1,\"band\":\"easy\""),
            "{by_family}"
        );
        assert!(
            by_family.contains(
                "\"key\":\"tiling\",\"n\":2,\"passes\":0,\"rate\":0,\"band\":\"extreme\""
            ),
            "{by_family}"
        );
        assert!(
            by_family
                .contains("\"band_counts\":{\"easy\":1,\"medium\":0,\"hard\":0,\"extreme\":1}"),
            "{by_family}"
        );
        let json = render_json(&[a]);
        assert!(json.contains("\"by_track\""), "{json}");
        assert!(json.contains("\"by_level\""), "{json}");
        assert!(json.contains("\"key\":\"1\""), "{json}");
        assert!(json.contains("\"key\":\"2\""), "{json}");
    }

    #[test]
    fn noise_dose_curve_grouped_density_level_with_area() {
        // Level 1: rates 1, 1/2, 0 at densities 1,2,3 ->
        // trapezoid area (1+.5)/2 + (.5+0)/2 = 1, span 2,
        // normalised 0.5. Density/language arrive via params
        // (string values, as extension runners record them).
        let text = "\
{\"id\":\"n1\",\"track\":\"noise\",\"level\":1,\"params\":{\"density\":\"1\",\"language\":\"en\"},\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"n2\",\"track\":\"noise\",\"level\":1,\"params\":{\"density\":\"2\",\"language\":\"en\"},\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"n3\",\"track\":\"noise\",\"level\":1,\"params\":{\"density\":\"2\",\"language\":\"en\"},\"verdict\":0,\"content_error_rate\":0.5}
{\"id\":\"n4\",\"track\":\"noise\",\"level\":1,\"params\":{\"density\":\"3\",\"language\":\"en\"},\"verdict\":0,\"content_error_rate\":1}
{\"id\":\"n5\",\"track\":\"noise\",\"level\":2,\"density\":1,\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"x\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}
";
        let a = analyse(text);
        let json = noise_dose_json(&a.rows);
        assert!(json.contains("\"status\":\"ok\""), "{json}");
        assert!(
            json.contains("\"density\":2,\"level\":1,\"n\":2,\"passes\":1,\"rate\":0.5"),
            "{json}"
        );
        assert!(json.contains("\"level\":1,\"points\":3,\"density_min\":1,\"density_max\":3,\"area\":1,\"normalized_area\":0.5"), "{json}");
        // Single-point level: raw area 0, normalised = rate.
        assert!(json.contains("\"level\":2,\"points\":1,\"density_min\":1,\"density_max\":1,\"area\":0,\"normalized_area\":1"), "{json}");
        assert!(json.contains("\"cumulative_area\":1"), "{json}");
    }

    #[test]
    fn read_pareto_is_correctness_gated_and_nondominated() {
        let text = "\
{\"id\":\"r1\",\"family\":\"read\",\"track\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"model_length\":100,\"canonical_length\":90,\"economy\":0.9}
{\"id\":\"r2\",\"family\":\"read\",\"track\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"model_length\":120,\"canonical_length\":90,\"economy_score\":0.75}
{\"id\":\"r3\",\"family\":\"read\",\"track\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"model_length\":90,\"canonical_length\":90}
{\"id\":\"r4\",\"family\":\"read\",\"track\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"model_length\":100,\"canonical_length\":90,\"economy\":0.9}
{\"id\":\"bad\",\"family\":\"read\",\"track\":\"read\",\"verdict\":0,\"content_error_rate\":1,\"model_length\":10,\"canonical_length\":90,\"economy\":1}
{\"id\":\"nolength\",\"family\":\"read\",\"track\":\"read\",\"verdict\":1,\"content_error_rate\":0}
";
        let a = analyse(text);
        // r3 economy derived min(1, 90/90) = 1 at length 90:
        // it dominates r1/r4 (100, 0.9) and r2 (120, 0.75).
        // The verdict=0 point (10, 1) is gated out entirely.
        let json = read_pareto_json(&a.rows);
        assert!(json.contains("\"gated_n\":4"), "{json}");
        assert!(json.contains("\"excluded_incorrect\":1"), "{json}");
        assert!(json.contains("\"excluded_missing_lengths\":1"), "{json}");
        assert!(json.contains("\"dominated_n\":3"), "{json}");
        assert!(json.contains("\"id\":\"r3\""), "{json}");
        assert!(!json.contains("\"id\":\"bad\""), "{json}");
        assert!(!json.contains("\"id\":\"r1\""), "{json}");
    }

    #[test]
    fn read_pareto_keeps_tradeoff_and_identical_points() {
        let text = "\
{\"id\":\"short\",\"family\":\"irregular\",\"verdict\":1,\"content_error_rate\":0,\"model_length\":50,\"canonical_length\":40,\"economy\":0.8}
{\"id\":\"exact\",\"family\":\"irregular\",\"verdict\":1,\"content_error_rate\":0,\"model_length\":40,\"canonical_length\":40,\"economy\":1}
{\"id\":\"exact2\",\"family\":\"irregular\",\"verdict\":1,\"content_error_rate\":0,\"model_length\":40,\"canonical_length\":40,\"economy\":1}
{\"id\":\"longer-same\",\"family\":\"irregular\",\"verdict\":1,\"content_error_rate\":0,\"model_length\":60,\"canonical_length\":40,\"economy\":0.8}
";
        let a = analyse(text);
        let json = read_pareto_json(&a.rows);
        // (40,1) dominates everything else; both identical
        // (40,1) points survive. Rescored READ rows carry no
        // read family/track, lengths alone mark them READ.
        assert!(json.contains("\"dominated_n\":2"), "{json}");
        assert!(json.contains("\"id\":\"exact\""), "{json}");
        assert!(json.contains("\"id\":\"exact2\""), "{json}");
        assert!(!json.contains("\"id\":\"short\""), "{json}");
    }

    #[test]
    fn cross_lingual_paired_agreement_and_delta() {
        let text = "\
{\"id\":\"p1-en\",\"pair_id\":\"p1\",\"language\":\"en\",\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"p1-ar\",\"pair_id\":\"p1\",\"params\":{\"language\":\"ar\"},\"verdict\":0,\"content_error_rate\":0.5}
{\"id\":\"p2-en\",\"pair_id\":\"p2\",\"language\":\"en\",\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"p2-ar\",\"pair_id\":\"p2\",\"language\":\"ar\",\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"solo-en\",\"pair_id\":\"p3\",\"language\":\"en\",\"verdict\":1,\"content_error_rate\":0}
";
        let a = analyse(text);
        let json = cross_lingual_json(&a.rows);
        assert!(json.contains("\"status\":\"ok\""), "{json}");
        assert!(json.contains("\"paired_groups\":2"), "{json}");
        assert!(json.contains("\"agreement_rate\":0.5"), "{json}");
        // p1: ar 0 vs en 1 -> abs 1, signed (en - ar) = 1;
        // p2: delta 0. Means: abs 0.5, signed 0.5.
        assert!(json.contains("\"mean_abs_delta\":0.5"), "{json}");
        assert!(json.contains("\"mean_signed_delta\":0.5"), "{json}");
        assert!(json.contains("\"mean_content_abs_delta\":0.25"), "{json}");
        assert!(json.contains("\"language\":\"ar\""), "{json}");
    }

    #[test]
    fn cross_lingual_no_data_variants_are_explicit() {
        let only_language =
            analyse("{\"id\":\"a\",\"language\":\"en\",\"verdict\":1,\"content_error_rate\":0}\n");
        let json = cross_lingual_json(&only_language.rows);
        assert!(json.contains("\"status\":\"no_data\""), "{json}");
        assert!(json.contains("pair_id"), "{json}");
        let only_pair =
            analyse("{\"id\":\"a\",\"pair_id\":\"p1\",\"verdict\":1,\"content_error_rate\":0}\n");
        let json = cross_lingual_json(&only_pair.rows);
        assert!(json.contains("\"status\":\"no_data\""), "{json}");
        assert!(json.contains("language"), "{json}");
        let incomplete = analyse(
            "{\"id\":\"a\",\"pair_id\":\"p1\",\"language\":\"en\",\"verdict\":1,\"content_error_rate\":0}\n",
        );
        let json = cross_lingual_json(&incomplete.rows);
        assert!(json.contains("\"status\":\"no_data\""), "{json}");
        assert!(json.contains("two or more languages"), "{json}");
    }

    #[test]
    fn eprocess_reported_beside_intervals_diagnostic_gate_closed() {
        // 30 strict passes in one family: E = 1.4^30 huge,
        // ever-crossed, yet headline gate stays closed
        // (premise declared, not discharged by replay).
        let mut text = String::new();
        for i in 0..30 {
            text.push_str(&format!(
                "{{\"id\":\"t{i}\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}}\n"
            ));
        }
        for i in 0..30 {
            text.push_str(&format!(
                "{{\"id\":\"u{i}\",\"family\":\"tiling\",\"verdict\":0,\"content_error_rate\":1}}\n"
            ));
        }
        let json = render_json(&[analyse(&text)]);
        assert!(json.contains("\"wilson95\":{\"low\":"), "{json}");
        assert!(
            json.contains("\"eprocess\":{\"status\":\"diagnostic_only\""),
            "{json}"
        );
        assert!(
            json.contains("\"headline_gate\":\"closed_until_premise_discharged_per_stream\""),
            "{json}"
        );
        assert!(
            json.contains("\"premise_status\":\"declared_undischarged\""),
            "{json}"
        );
        assert!(json.contains("\"headline_eligible\":false"), "{json}");
        assert!(
            !json.contains("\"headline_eligible\":true"),
            "no replayed stream may gate headline: {json}"
        );
        assert!(json.contains("\"rejected\":true"), "{json}");
        assert!(json.contains("\"factor_success\":1.4"), "{json}");
        assert!(json.contains("\"factor_failure\":0.6,"), "{json}");
        assert!(json.contains("E[factor | past] <= 1"), "{json}");
        // e-BH across the two families: symmetry final E is
        // astronomically past K/alpha = 40, tiling E ~ 0.
        assert!(
            json.contains("\"e_bh_across_families\":{\"alpha\":0.05,\"k\":2,\"rejected_families\":[\"symmetry\"],"),
            "{json}"
        );
        assert!(json.contains("\"eprocess_e_bh_across_labels\""), "{json}");
        // Headline ruler untouched.
        assert!(json.contains("\"headline_ruler_changed\":false"), "{json}");
    }

    #[test]
    fn eprocess_empty_and_weak_streams_are_no_evidence_not_zero() {
        let json = render_json(&[analyse("\n")]);
        // Empty stream: E = 1 by definition, n = 0, anytime
        // p = 1, not rejected, gate closed.
        assert!(
            json.contains(
                "\"overall\":{\"n\":0,\"passes\":0,\"log_e\":0,\"e_value\":1,\"max_log_e\":0,\"anytime_p\":1,\"alpha\":0.05,\"rejected\":false"
            ),
            "{json}"
        );
        assert!(json.contains("\"k\":0,\"rejected_families\":[]"), "{json}");
        // All-fail stream: E shrinks, never rejects.
        let weak = analyse(
            "{\"id\":\"a\",\"family\":\"f\",\"verdict\":0,\"content_error_rate\":1}\n{\"id\":\"b\",\"family\":\"f\",\"verdict\":0,\"content_error_rate\":1}\n",
        );
        let json = render_json(&[weak]);
        assert!(json.contains("\"anytime_p\":1"), "{json}");
        assert!(!json.contains("\"rejected\":true"), "{json}");
    }

    #[test]
    fn eprocess_stream_order_matters_for_max_not_final() {
        // Same passes/n, different order: final log_e equal,
        // max_log_e (hence anytime p) differs. Reporting
        // must not pretend order-free anytime validity.
        let early = analyse(
            "{\"id\":\"a\",\"verdict\":1,\"content_error_rate\":0}\n{\"id\":\"b\",\"verdict\":1,\"content_error_rate\":0}\n{\"id\":\"c\",\"verdict\":0,\"content_error_rate\":1}\n{\"id\":\"d\",\"verdict\":0,\"content_error_rate\":1}\n",
        );
        let late = analyse(
            "{\"id\":\"a\",\"verdict\":0,\"content_error_rate\":1}\n{\"id\":\"b\",\"verdict\":0,\"content_error_rate\":1}\n{\"id\":\"c\",\"verdict\":1,\"content_error_rate\":0}\n{\"id\":\"d\",\"verdict\":1,\"content_error_rate\":0}\n",
        );
        let e_early = eprocess_stream(&early.rows.iter().collect::<Vec<_>>());
        let e_late = eprocess_stream(&late.rows.iter().collect::<Vec<_>>());
        assert!((e_early.log_value() - e_late.log_value()).abs() < 1e-12);
        assert!(e_early.max_log_value() > e_late.max_log_value());
        assert!(e_early.anytime_p() < e_late.anytime_p());
    }

    #[test]
    fn cluster_robust_reported_beside_intervals_diagnostic_gate_closed() {
        // Perfect within-family correlation: 10 families
        // all-pass, 10 all-fail, 12 each. ICC=1, DEFF=12,
        // n_eff=20 of N=240; gate still closed.
        let mut text = String::new();
        for f in 0..20 {
            for i in 0..12 {
                text.push_str(&format!(
                    "{{\"id\":\"f{f}t{i}\",\"family\":\"fam{f}\",\"verdict\":{},\"content_error_rate\":0}}\n",
                    usize::from(f < 10)
                ));
            }
        }
        let json = render_json(&[analyse(&text)]);
        assert!(
            json.contains("\"cluster_robust\":{\"status\":\"diagnostic_only\""),
            "{json}"
        );
        assert!(
            json.contains("\"headline_gate\":\"closed_until_cluster_premise_discharged\""),
            "{json}"
        );
        assert!(
            json.contains("\"clusters\":20,\"n\":240,\"passes\":120"),
            "{json}"
        );
        assert!(json.contains("\"icc\":1,\"icc_clamped\":1"), "{json}");
        assert!(json.contains("\"deff\":12,\"n_eff\":20"), "{json}");
        assert!(json.contains("\"few_clusters\":false"), "{json}");
        assert!(
            !json.contains("\"headline_eligible\":true"),
            "no replayed cluster report may gate headline: {json}"
        );
        assert!(json.contains("\"headline_ruler_changed\":false"), "{json}");
        // Top-level metadata declares the premise.
        assert!(json.contains("\"cluster_robust\":{\"methods\":["), "{json}");
    }

    #[test]
    fn cluster_robust_no_data_and_single_family_are_explicit() {
        let json = render_json(&[analyse("\n")]);
        assert!(
            json.contains(
                "\"cluster_robust\":{\"status\":\"no_data\",\"headline_gate\":\"closed_until_cluster_premise_discharged\",\"cluster_unit\":\"family\",\"clusters\":0,\"n\":0,\"icc\":null,\"deff\":null,\"n_eff\":null,\"cluster_t95\":null"
            ),
            "{json}"
        );
        // One family: rate defined, ICC/DEFF/n_eff/interval
        // null (no between-family information), few=true.
        let one = analyse(
            "{\"id\":\"a\",\"family\":\"f\",\"verdict\":1,\"content_error_rate\":0}\n{\"id\":\"b\",\"family\":\"f\",\"verdict\":0,\"content_error_rate\":1}\n",
        );
        let json = render_json(&[one]);
        assert!(
            json.contains("\"clusters\":1,\"n\":2,\"passes\":1"),
            "{json}"
        );
        assert!(json.contains("\"icc\":null,\"icc_clamped\":null"), "{json}");
        assert!(json.contains("\"deff\":null,\"n_eff\":null"), "{json}");
        assert!(json.contains("\"cluster_t95\":null"), "{json}");
        assert!(json.contains("\"few_clusters\":true"), "{json}");
    }

    #[test]
    fn cluster_robust_informative_size_keeps_task_weighted_rate() {
        // Family A 8/10, family B 4/20: task rate 0.4,
        // unweighted cluster mean 0.5; estimand stays 0.4.
        let mut text = String::new();
        for i in 0..10 {
            text.push_str(&format!(
                "{{\"id\":\"a{i}\",\"family\":\"A\",\"verdict\":{},\"content_error_rate\":0}}\n",
                usize::from(i < 8)
            ));
        }
        for i in 0..20 {
            text.push_str(&format!(
                "{{\"id\":\"b{i}\",\"family\":\"B\",\"verdict\":{},\"content_error_rate\":0}}\n",
                usize::from(i < 4)
            ));
        }
        let json = render_json(&[analyse(&text)]);
        assert!(
            json.contains("\"estimand\":\"task_weighted_strict_rate\""),
            "{json}"
        );
        assert!(
            json.contains("\"rate\":0.4,\"unweighted_cluster_mean\":0.5"),
            "{json}"
        );
    }

    #[test]
    fn cluster_by_branch_concentrated_rho_beside_uniform_gate_closed() {
        // Track hot: 10 families all-pass + 10 all-fail
        // (rho = 1). Track flat: 20 families exactly half
        // (rho < 0). Per-branch rho must show the
        // concentration the uniform pooled rho dilutes;
        // gate stays closed, ruler unchanged.
        let mut text = String::new();
        for f in 0..20 {
            for i in 0..12 {
                text.push_str(&format!(
                    "{{\"id\":\"h{f}t{i}\",\"family\":\"hotfam{f}\",\"track\":\"hot\",\"verdict\":{},\"content_error_rate\":0}}\n",
                    usize::from(f < 10)
                ));
                text.push_str(&format!(
                    "{{\"id\":\"g{f}t{i}\",\"family\":\"flatfam{f}\",\"track\":\"flat\",\"verdict\":{},\"content_error_rate\":0}}\n",
                    usize::from(i < 6)
                ));
            }
        }
        let json = render_json(&[analyse(&text)]);
        assert!(
            json.contains("\"cluster_by_branch\":{\"status\":\"diagnostic_only\""),
            "{json}"
        );
        assert!(json.contains("\"branch\":\"hot\""), "{json}");
        assert!(
            json.contains("\"rho_max_branch\":\"hot\",\"rho_max\":1"),
            "{json}"
        );
        assert!(json.contains("\"branches_undefined_se\":0"), "{json}");
        assert!(
            !json.contains("\"headline_eligible\":true"),
            "no replayed per-branch report may gate headline: {json}"
        );
        assert!(json.contains("\"headline_ruler_changed\":false"), "{json}");
        assert!(
            json.contains("\"cluster_by_branch\":{\"methods\":["),
            "{json}"
        );
    }

    #[test]
    fn cluster_by_branch_single_family_track_is_no_data_combined() {
        // One track, one family: rho/SE unidentified, so
        // combined fields are null, never rho = 0 assumed.
        let one = analyse(
            "{\"id\":\"a\",\"family\":\"f\",\"track\":\"t\",\"verdict\":1,\"content_error_rate\":0}\n{\"id\":\"b\",\"family\":\"f\",\"track\":\"t\",\"verdict\":0,\"content_error_rate\":1}\n",
        );
        let json = render_json(&[one]);
        assert!(json.contains("\"branches_undefined_se\":1"), "{json}");
        assert!(json.contains("\"combined_se\":null"), "{json}");
        assert!(json.contains("\"combined_t95\":null"), "{json}");
        // Empty input: explicit no_data section.
        let json = render_json(&[analyse("\n")]);
        assert!(
            json.contains("\"cluster_by_branch\":{\"status\":\"no_data\""),
            "{json}"
        );
    }

    #[test]
    fn empty_and_invalid_inputs() {
        let a = analyse("\n\n");
        assert_eq!(a.scored_rows, 0);
        assert_eq!(a.strict_rate(), None);
        let json = render_json(&[a]);
        assert!(
            json.contains(
                "\"strict\":{\"n\":0,\"passes\":0,\"rate\":null,\"wilson95\":null,\"hoeffding95\":null,\"empirical_bernstein95\":null}"
            ),
            "{json}"
        );
        assert!(analyze_jsonl("m", "not json\n").is_err());
        assert!(analyze_jsonl("m", "[1,2]\n").is_err());
        assert!(analyze_jsonl(
            "m",
            "{\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}\n"
        )
        .is_err());
        assert!(analyze_jsonl(
            "m",
            "{\"id\":\"a\",\"verdict\":2,\"content_error_rate\":0}\n"
        )
        .is_err());
        assert!(
            analyze_inputs(&[("m".into(), String::new()), ("m".into(), String::new())]).is_err()
        );
    }

    #[test]
    fn adversarial_rows_are_loud_never_double_counted() {
        // Same id+attempt (both absent), differing verdict:
        // previously scored twice (1 pass + 1 fail, n=2).
        let dup = "\
{\"id\":\"a\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"a\",\"family\":\"symmetry\",\"verdict\":0,\"content_error_rate\":1}
";
        assert!(analyze_jsonl("m", dup).is_err());
        // Distinct attempts of one id remain legitimate.
        let attempts = "\
{\"id\":\"a\",\"attempt\":1,\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"a\",\"attempt\":2,\"verdict\":0,\"content_error_rate\":1}
";
        assert_eq!(analyse(attempts).scored_rows, 2);
        for row in [
            // Provider error carrying a verdict: not a model result.
            "{\"id\":\"b\",\"verdict\":0,\"content_error_rate\":1,\"error\":\"quota\"}\n",
            // Fractional verdict is not the binary headline verdict.
            "{\"id\":\"c\",\"verdict\":0.5,\"content_error_rate\":0}\n",
            // Error rates above 1 corrupt every mean they enter.
            "{\"id\":\"d\",\"verdict\":0,\"content_error_rate\":2.5}\n",
            "{\"id\":\"e\",\"verdict\":0,\"content_error_rate\":0,\"form_error_rate\":1.5}\n",
            "{\"id\":\"f\",\"verdict\":1,\"content_error_rate\":0,\"economy\":-2}\n",
        ] {
            assert!(analyze_jsonl("m", row).is_err(), "row: {row}");
        }
    }

    #[test]
    fn unequal_label_denominators_carry_comparability_warning() {
        let analyses = analyze_inputs(&[
            (
                "A".into(),
                "{\"id\":\"x\",\"verdict\":1,\"content_error_rate\":0}\n{\"id\":\"y\",\"verdict\":0,\"content_error_rate\":1}\n".into(),
            ),
            (
                "B".into(),
                "{\"id\":\"x\",\"verdict\":1,\"content_error_rate\":0}\n".into(),
            ),
        ])
        .unwrap();
        let json = render_json(&analyses);
        assert!(
            json.contains("\"status\":\"unequal_denominators\""),
            "{json}"
        );
        assert!(json.contains("\"common_scored_tasks\":1"), "{json}");
        assert!(json.contains("\"only_in_this_label\":1"), "{json}");
        assert!(render_json(&[]).contains("\"status\":\"no_data\""));
    }

    #[test]
    fn multiple_labels_render_in_input_order() {
        let analyses = analyze_inputs(&[
            (
                "second".into(),
                "{\"id\":\"a\",\"verdict\":0,\"content_error_rate\":1}\n".into(),
            ),
            (
                "first".into(),
                "{\"id\":\"b\",\"verdict\":1,\"content_error_rate\":0}\n".into(),
            ),
        ])
        .unwrap();
        let json = render_json(&analyses);
        let second = json.find("\"second\"").unwrap();
        let first = json.find("\"first\"").unwrap();
        assert!(second < first, "{json}");
        assert!(json.contains("\"provider_neutral\":true"), "{json}");
    }

    use engine_core::fnv1a;

    const VALID_SET: &str = "\
{\"id\":\"a\",\"family\":\"symmetry\",\"level\":1,\"density\":0.1,\"language\":\"ar\",\"pair_id\":\"p1\",\"attempt\":1,\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0}
{\"id\":\"a\",\"family\":\"symmetry\",\"level\":1,\"density\":0.1,\"language\":\"ar\",\"pair_id\":\"p1\",\"attempt\":2,\"verdict\":0,\"content_error_rate\":0.5,\"form_error_rate\":0.25}
{\"id\":\"b\",\"family\":\"symmetry\",\"level\":2,\"density\":0.2,\"language\":\"en\",\"pair_id\":\"p1\",\"attempt\":1,\"verdict\":1,\"content_error_rate\":0.25,\"form_error_rate\":0}
{\"id\":\"r1\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"model_length\":10,\"canonical_length\":8}
{\"id\":\"r2\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"model_length\":12,\"canonical_length\":9}
{\"id\":\"c\",\"family\":\"tiling\",\"error\":\"quota\",\"verdict\":null}
";

    #[test]
    fn valid_data_render_fingerprint() {
        // Fixed synthetic valid set: JSON bytes must not move
        // when no-data handling changes. Updated 2026-12-23
        // for the deliberate coverage-interval fields
        // (hoeffding95 / empirical_bernstein95 + premise
        // metadata); len 4123 -> 6442. Updated 2026-12-24
        // for the deliberate e-process fields (per-label
        // eprocess section, e-BH across families/labels,
        // premise/gate metadata); len 6442 -> 8647. Updated
        // 2026-12-24 (next5 team2) for the deliberate
        // cluster-robust fields (per-label cluster_robust
        // section + premise/gate metadata); len 8647 -> 10105.
        // Updated 2026-12-24 (next8 team2) for the deliberate
        // per-branch cluster fields (per-label cluster_by_branch
        // section + premise/gate metadata); len 10105 -> 11789.
        let rendered = render_json(&[analyse(VALID_SET)]);
        assert_eq!(rendered.len(), 11789, "fingerprint len {}", rendered.len());
        assert_eq!(
            fnv1a(&rendered),
            0x85d4_ee9b_8354_92ce,
            "fingerprint {:016x}",
            fnv1a(&rendered)
        );
    }

    #[test]
    fn nonfinite_values_never_render_as_bare_json_tokens() {
        assert_eq!(fmt_num(f64::NAN), "null");
        assert_eq!(fmt_num(f64::INFINITY), "null");
        assert_eq!(fmt_num(f64::NEG_INFINITY), "null");
        assert_eq!(fmt_num(0.0), "0");
        assert_eq!(fmt_num(0.25), "0.25");
        assert_eq!(opt_num(Some(f64::NAN)), "null");
        // A NaN/inf in a mean input is excluded from both the
        // sum and the count, never averaged in as a score.
        assert_eq!(mean_json(&[f64::NAN, 0.5]), "{\"n\":1,\"mean\":0.5}");
        assert_eq!(mean_json(&[f64::INFINITY]), "{\"n\":0,\"mean\":null}");
        assert_eq!(mean_json(&[]), "{\"n\":0,\"mean\":null}");
        // Overflowed mean of finite huge values: null, not inf.
        assert_eq!(mean_json(&[1e308, 1e308]), "{\"n\":2,\"mean\":null}");
        assert_eq!(population_variance(&[f64::NAN]), None);
        assert_eq!(population_variance(&[0.0, 1.0]), Some(0.25));
    }

    #[test]
    fn nonfinite_group_keys_sort_as_strings_not_nan() {
        // "NaN"/"inf" level/density strings must not become
        // NaN sort keys (inconsistent comparator: NaN == 1 and
        // NaN == 2 while 1 < 2).
        assert_eq!(key_order("NaN").0, 1);
        assert_eq!(key_order("inf").0, 1);
        assert_eq!(key_order("-inf").0, 1);
        assert_eq!(key_order("2").0, 0);
        let text = "\
{\"id\":\"a\",\"family\":\"symmetry\",\"level\":\"NaN\",\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"b\",\"family\":\"symmetry\",\"level\":\"1\",\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"c\",\"family\":\"symmetry\",\"level\":\"2\",\"verdict\":0,\"content_error_rate\":1}
{\"id\":\"d\",\"family\":\"symmetry\",\"level\":\"inf\",\"verdict\":0,\"content_error_rate\":1}
";
        let json = render_json(&[analyse(text)]);
        let by_level = &json[json.find("\"by_level\"").unwrap()..];
        let pos = |key: &str| by_level.find(&format!("\"key\":\"{key}\"")).unwrap();
        assert!(pos("1") < pos("2"), "{json}");
        assert!(pos("2") < pos("NaN"), "{json}");
        assert!(pos("2") < pos("inf"), "{json}");
    }

    #[test]
    fn nonfinite_lengths_via_params_string_are_loud() {
        // The params-string numeric path must not smuggle NaN/inf
        // lengths past the negative check (NaN < 0 is false):
        // previously a NaN model_length reached the READ Pareto
        // scan, whose group loop never advanced (hang), and
        // rendered as a bare NaN token.
        for params in [
            "model_length=NaN,economy=0.5",
            "model_length=inf,economy=0.5",
            "canonical_length=NaN,model_length=10",
        ] {
            let text = format!(
                "{{\"id\":\"r\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"params\":\"{params}\"}}\n"
            );
            assert!(analyze_jsonl("m", &text).is_err(), "params {params}");
        }
    }

    #[test]
    fn nonfinite_rate_is_no_data_band_not_extreme() {
        assert_eq!(difficulty_band(f64::NAN), "no_data");
        assert_eq!(difficulty_band(f64::INFINITY), "no_data");
        assert_eq!(difficulty_band(0.0), "extreme");
        assert_eq!(wilson_interval(3, 2), None);
    }
}
