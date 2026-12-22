//! Leaderboard by capability track (branch), never one merged
//! number alone.
//!
//! Mizan now spans spatial 2D drawing, noise/multilingual
//! decoding, symbolic glyph drawing, semantic/compositional
//! composition, custom-question conversion, and READ description
//! economy. A single merged score hides exactly the strength /
//! weakness profile a developer needs, so every leaderboard row
//! is split into tracks first and the overall row is reported
//! only alongside them.
//!
//! Input is result JSONL as written by the measurement runners:
//! one JSON object per line with at least `id`, `family`,
//! `verdict` (0/1) and `content_error_rate`; `form_error_rate`
//! and `economy_score` (READ) are used when present. Raw-reply
//! rows (no verdict, no content error, no error) are counted as
//! unscored, never silently dropped; provider-error rows are
//! counted separately, including error rows without an id. A
//! row carrying both a non-empty `error` and a verdict, or only
//! one of verdict/content error, is corrupt evidence and a loud
//! error — it is never reinterpreted as a model result or
//! quietly removed from the denominator. Duplicate scored rows
//! for one task id (streaming + batch re-score) collapse only
//! when every scored field (family/track, verdict, content,
//! form, economy) agrees exactly; any disagreement is a loud
//! error, never silently averaged or order-dependent.
//!
//! Comparability: entries whose scored task-id sets differ are
//! flagged with an explicit warning (per-model denominators,
//! common tasks, tasks unique to each model) in both Markdown
//! and JSON; their overall rows are not directly comparable.
//!
//! Track assignment is a partition: every scored task belongs
//! to exactly one track, so track counts and strict counts sum
//! to the overall row (proven abstractly in
//! `lean/Leaderboard.lean`). A track with no scored tasks is
//! reported as no data, never as zero.

use engine_text::custom::JsonValue;
use std::collections::BTreeMap;

/// One capability track (branch) of the leaderboard.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Track {
    /// Spatial 2D drawing: symmetry, tiling, irregular,
    /// pyramid, combined couplings, symbol-permuted variants.
    Spatial2d,
    /// Noise-channel and mixed-language decoding/encoding.
    NoiseMultilingual,
    /// Symbolic glyph drawing (letter rendered in symbols,
    /// alone or inside a distracting composition).
    GlyphDrawing,
    /// Semantic and compositional tasks (meaning inside the
    /// drawing, intertwined parts verified jointly).
    SemanticCompositional,
    /// Custom-question conversion (user question + known
    /// answer turned into a drawing task).
    CustomQuestion,
    /// READ: describe a drawing in the taught format; scored
    /// by exact regeneration plus description economy.
    ReadEconomy,
    /// Dynamic relational rules between symbols interlocked
    /// with a colour law (relational-rules extension).
    RelationalRules,
}

impl Track {
    /// All tracks, in report order.
    pub const ALL: [Track; 7] = [
        Track::Spatial2d,
        Track::NoiseMultilingual,
        Track::GlyphDrawing,
        Track::SemanticCompositional,
        Track::CustomQuestion,
        Track::ReadEconomy,
        Track::RelationalRules,
    ];

    /// Stable machine name.
    pub fn name(self) -> &'static str {
        match self {
            Track::Spatial2d => "spatial_2d",
            Track::NoiseMultilingual => "noise_multilingual",
            Track::GlyphDrawing => "glyph_drawing",
            Track::SemanticCompositional => "semantic_compositional",
            Track::CustomQuestion => "custom_question",
            Track::ReadEconomy => "read_economy",
            Track::RelationalRules => "relational_rules",
        }
    }

    /// Human label for reports.
    pub fn label(self) -> &'static str {
        match self {
            Track::Spatial2d => "Spatial 2D",
            Track::NoiseMultilingual => "Noise / multilingual decoding",
            Track::GlyphDrawing => "Symbolic glyph drawing",
            Track::SemanticCompositional => "Semantic / compositional",
            Track::CustomQuestion => "Custom question",
            Track::ReadEconomy => "READ description economy",
            Track::RelationalRules => "Dynamic relational rules",
        }
    }
}

/// Assign a scored row to exactly one track from its `family`
/// (and `id` / `extension` when present). Order matters: READ
/// and noise/mixed extensions first, then glyph, custom,
/// semantic/compositional, and spatial as the drawing default
/// for the classic families. Unknown families are a loud
/// error so a new family is classified deliberately, never
/// silently merged.
pub fn track_of(family: &str, id: &str, extension: Option<&str>) -> Result<Track, String> {
    let fam = family.to_ascii_lowercase();
    let ext = extension.unwrap_or("").to_ascii_lowercase();
    let idl = id.to_ascii_lowercase();
    if fam.contains("relational") || ext.contains("relational") {
        return Ok(Track::RelationalRules);
    }
    if fam.contains("read") || ext.contains("read") || idl.starts_with("read") {
        return Ok(Track::ReadEconomy);
    }
    if fam.contains("noise")
        || fam.contains("mixed")
        || ext.contains("noise")
        || ext.contains("mixed")
    {
        return Ok(Track::NoiseMultilingual);
    }
    if fam.contains("glyph") || ext.contains("glyph") || idl.contains("glyph") {
        return Ok(Track::GlyphDrawing);
    }
    if fam.contains("custom") || ext.contains("custom") {
        return Ok(Track::CustomQuestion);
    }
    if fam.contains("semantic") || fam.contains("compositional") {
        return Ok(Track::SemanticCompositional);
    }
    const SPATIAL: [&str; 8] = [
        "symmetry",
        "tiling",
        "irregular",
        "pyramid",
        "symmetry_tiling",
        "symmetry_irregular",
        "symmetry_permuted",
        "tiling_permuted",
    ];
    if SPATIAL.contains(&fam.as_str()) {
        return Ok(Track::Spatial2d);
    }
    Err(format!(
        "unknown family {family:?} (id {id:?}): classify it into a leaderboard track deliberately"
    ))
}

/// Aggregated metrics for one track (or the overall row).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct TrackStats {
    /// Scored tasks.
    pub n: usize,
    /// Strict solves (verdict 1).
    pub strict: usize,
    /// Content-perfect tasks (content error exactly 0).
    pub content_perfect: usize,
    /// Sum of content error rates.
    pub content_error_sum: f64,
    /// Sum of form error rates over rows that carry one.
    pub form_error_sum: f64,
    /// Rows carrying a form error rate.
    pub form_n: usize,
    /// Sum of READ economy scores over rows that carry one.
    pub economy_sum: f64,
    /// Rows carrying an economy score.
    pub economy_n: usize,
}

impl TrackStats {
    fn add(
        &mut self,
        verdict: f64,
        content_error: f64,
        form_error: Option<f64>,
        economy: Option<f64>,
    ) {
        self.n += 1;
        if verdict == 1.0 {
            self.strict += 1;
        }
        if content_error == 0.0 {
            self.content_perfect += 1;
        }
        self.content_error_sum += content_error;
        if let Some(f) = form_error {
            self.form_error_sum += f;
            self.form_n += 1;
        }
        if let Some(e) = economy {
            self.economy_sum += e;
            self.economy_n += 1;
        }
    }

    /// Mean content error rate, if any task was scored. A
    /// non-finite sum (forged stats, overflowed economy-style
    /// accumulation, an upstream NaN no-data value summed in)
    /// is no data (`None`), never a NaN/inf score.
    pub fn mean_content_error(&self) -> Option<f64> {
        finite_mean(self.content_error_sum, self.n)
    }

    /// Mean form error rate over rows carrying one.
    pub fn mean_form_error(&self) -> Option<f64> {
        finite_mean(self.form_error_sum, self.form_n)
    }

    /// Mean READ economy score over rows carrying one.
    pub fn mean_economy(&self) -> Option<f64> {
        finite_mean(self.economy_sum, self.economy_n)
    }
}

fn finite_mean(sum: f64, n: usize) -> Option<f64> {
    if n == 0 {
        return None;
    }
    let mean = sum / n as f64;
    mean.is_finite().then_some(mean)
}

/// One model's leaderboard entry: per-track stats plus overall.
#[derive(Clone, Debug)]
pub struct ModelEntry {
    /// Display label (route/caveats belong in `note`).
    pub label: String,
    /// Caveat note (partial, relay, contamination, ...).
    pub note: String,
    /// Per-track stats; every track is present, possibly empty.
    pub tracks: BTreeMap<Track, TrackStats>,
    /// Overall stats over all scored tasks.
    pub overall: TrackStats,
    /// Provider-error rows never scored: distinct error task
    /// ids plus error rows carrying no id at all.
    pub provider_errors: usize,
    /// Provider-error rows that carried no task id (included
    /// in `provider_errors`, named separately for audit).
    pub provider_errors_without_id: usize,
    /// Raw/unscored rows (no verdict, content error, or error).
    pub unscored_rows: usize,
    /// Duplicate scored rows collapsed (streaming + batch).
    pub duplicates_collapsed: usize,
    /// Scored task ids, sorted; the comparability basis.
    pub scored_ids: Vec<String>,
}

fn num(v: Option<&JsonValue>) -> Option<f64> {
    match v {
        Some(JsonValue::Int(s)) => s.parse().ok(),
        Some(JsonValue::Float(f)) => Some(*f),
        _ => None,
    }
}

/// Build one model entry from result JSONL text. Legacy rows
/// without provenance fields remain readable as historical
/// descriptive records; explicitly non-unique or
/// unrecognised-certificate rows are always refused.
pub fn entry_from_jsonl(label: &str, note: &str, text: &str) -> Result<ModelEntry, String> {
    entry_from_jsonl_with_provenance(label, note, text, false)
}

/// Build one model entry, optionally requiring schema-v2
/// provenance on every scored row (`unique: true`, recognised
/// `certificate_method`, `checker_id`, `answer_domain`,
/// `equivalence`). Official/new leaderboards should require it;
/// historical replay may not.
pub fn entry_from_jsonl_with_provenance(
    label: &str,
    note: &str,
    text: &str,
    require_provenance: bool,
) -> Result<ModelEntry, String> {
    // id -> (verdict, content_error, form_error, economy, track, family)
    type ScoredRow = (f64, f64, Option<f64>, Option<f64>, Track, String);
    let mut scored: BTreeMap<String, ScoredRow> = BTreeMap::new();
    let mut error_ids: Vec<String> = Vec::new();
    let mut provider_errors_without_id = 0usize;
    let mut unscored_rows = 0usize;
    let mut duplicates_collapsed = 0usize;
    for (lineno, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let row = JsonValue::parse(line)
            .map_err(|e| format!("{label} line {}: bad JSON: {e}", lineno + 1))?;
        if !matches!(row, JsonValue::Obj(_)) {
            return Err(format!(
                "{label} line {}: row is not a JSON object; refusing to drop it silently",
                lineno + 1
            ));
        }
        let id = row
            .get("id")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .trim()
            .to_string();
        let verdict = num(row.get("verdict"));
        let content_error = num(row.get("content_error_rate"));
        let has_error = match row.get("error") {
            Some(JsonValue::Null) | None => false,
            Some(JsonValue::Str(s)) => !s.trim().is_empty(),
            Some(_) => true,
        };
        // Locked attrition rule + log-data consistency gate
        // (2026-12-22 fairness fix, gap 5): a provider-failed
        // row carrying a verdict is the Sol wave-2 shape
        // (7 rows, 3.76pp swing) and is refused, never counted
        // as a model zero; one final row per task id, so an id
        // cannot be both provider-error and scored.
        let finish = row
            .get("finish_reason")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        if matches!(finish, "failed" | "error" | "provider_error")
            && (verdict.is_some() || content_error.is_some())
        {
            return Err(format!(
                "{label} line {}: provider-failed row (finish_reason={finish}) \
                 carries a scored verdict; locked attrition rule: provider \
                 failure is no-data, never a model zero — refusing to count it",
                lineno + 1
            ));
        }
        if has_error {
            if verdict.is_some() || content_error.is_some() {
                return Err(format!(
                    "{label} line {}: row carries both an error and a scored \
                     verdict/content_error; refusing to count a provider error \
                     as a model result or to guess which it is",
                    lineno + 1
                ));
            }
            if id.is_empty() {
                provider_errors_without_id += 1;
            } else if !error_ids.contains(&id) {
                error_ids.push(id);
            }
            continue;
        }
        // A present-but-non-numeric verdict/content_error, or
        // exactly one of the pair, is a corrupt scored row:
        // loud, never silently dropped from the denominator.
        let verdict_present = !matches!(row.get("verdict"), None | Some(JsonValue::Null));
        let content_present =
            !matches!(row.get("content_error_rate"), None | Some(JsonValue::Null));
        if verdict_present && verdict.is_none() {
            return Err(format!(
                "{label} line {}: verdict is present but not numeric",
                lineno + 1
            ));
        }
        if content_present && content_error.is_none() {
            return Err(format!(
                "{label} line {}: content_error_rate is present but not numeric",
                lineno + 1
            ));
        }
        let (Some(verdict), Some(content_error)) = (verdict, content_error) else {
            if verdict.is_some() || content_error.is_some() {
                return Err(format!(
                    "{label} line {}: scored row has only one of \
                     verdict/content_error_rate; refusing to drop it silently",
                    lineno + 1
                ));
            }
            unscored_rows += 1; // raw reply row, counted
            continue;
        };
        // Provenance gate: a row that explicitly says its task
        // was not proven unique, or names an unrecognised
        // certificate, can never enter a Mizan leaderboard.
        // Legacy rows without provenance fields remain readable
        // as historical descriptive records; new measurement
        // rows should carry unique/certificate_method.
        if matches!(row.get("unique"), Some(JsonValue::Bool(false))) {
            return Err(format!(
                "{label} line {}: scored row is explicitly not proven unique; refusing leaderboard admission",
                lineno + 1
            ));
        }
        if let Some(method) = row.get("certificate_method").and_then(|v| v.as_str()) {
            const RECOGNISED: [&str; 8] = [
                "propagation",
                "exhaustive",
                "propagation(private-constraints)",
                "extension-certificate",
                "relational-certificate",
                "mosaic-certificate",
                "injective-encoding",
                "equivalence-class",
            ];
            if !RECOGNISED.contains(&method) {
                return Err(format!(
                    "{label} line {}: unrecognised certificate_method {method:?}; refusing leaderboard admission",
                    lineno + 1
                ));
            }
        }
        if require_provenance {
            let proven = matches!(row.get("unique"), Some(JsonValue::Bool(true)));
            let fields_ok = [
                "certificate_method",
                "checker_id",
                "answer_domain",
                "equivalence",
            ]
            .iter()
            .all(|key| {
                row.get(key)
                    .and_then(|v| v.as_str())
                    .is_some_and(|v| !v.trim().is_empty())
            });
            if !proven || !fields_ok {
                return Err(format!(
                    "{label} line {}: scored row lacks schema-v2 provenance (unique/certificate_method/checker_id/answer_domain/equivalence); refusing official leaderboard admission",
                    lineno + 1
                ));
            }
        }
        if !(verdict == 0.0 || verdict == 1.0)
            || !content_error.is_finite()
            || !(0.0..=1.0).contains(&content_error)
        {
            return Err(format!(
                "{label} line {}: scored row has invalid verdict/content_error ({verdict}/{content_error})",
                lineno + 1
            ));
        }
        if id.is_empty() {
            return Err(format!(
                "{label} line {}: scored row without id",
                lineno + 1
            ));
        }
        let family = row.get("family").and_then(|v| v.as_str()).unwrap_or("");
        let extension = row.get("extension").and_then(|v| v.as_str());
        let track = track_of(family, &id, extension)
            .map_err(|e| format!("{label} line {}: {e}", lineno + 1))?;
        // Optional scored fields, when present, must be valid
        // numbers in range; a corrupt form/economy value must
        // not silently vanish from (or skew) its mean.
        let optional_num = |key: &str| -> Result<Option<f64>, String> {
            match row.get(key) {
                None | Some(JsonValue::Null) => Ok(None),
                Some(_) => num(row.get(key)).map(Some).ok_or_else(|| {
                    format!(
                        "{label} line {}: {key} is present but not numeric",
                        lineno + 1
                    )
                }),
            }
        };
        let form_error = optional_num("form_error_rate")?;
        if let Some(f) = form_error {
            if !f.is_finite() || !(0.0..=1.0).contains(&f) {
                return Err(format!(
                    "{label} line {}: form_error_rate {f} outside [0, 1]",
                    lineno + 1
                ));
            }
        }
        let economy = optional_num("economy_score")?;
        if let Some(e) = economy {
            if !e.is_finite() || e < 0.0 {
                return Err(format!(
                    "{label} line {}: economy_score {e} is negative or non-finite",
                    lineno + 1
                ));
            }
        }
        let parsed: ScoredRow = (
            verdict,
            content_error,
            form_error,
            economy,
            track,
            family.to_string(),
        );
        match scored.get(&id) {
            Some(prev) => {
                if *prev != parsed {
                    return Err(format!(
                        "{label}: duplicate scored rows for {id:?} disagree \
                         (verdict {}/{}, content_error {}/{}, form {:?}/{:?}, \
                         economy {:?}/{:?}, track {:?}/{:?}, family {:?}/{:?}); \
                         refusing to average or keep the first silently",
                        prev.0,
                        verdict,
                        prev.1,
                        content_error,
                        prev.2,
                        form_error,
                        prev.3,
                        economy,
                        prev.4,
                        track,
                        prev.5,
                        family
                    ));
                }
                duplicates_collapsed += 1;
            }
            None => {
                scored.insert(id, parsed);
            }
        }
    }
    let mut tracks: BTreeMap<Track, TrackStats> = Track::ALL
        .iter()
        .map(|t| (*t, TrackStats::default()))
        .collect();
    let mut overall = TrackStats::default();
    for (verdict, content_error, form_error, economy, track, _family) in scored.values() {
        tracks.get_mut(track).expect("all tracks pre-inserted").add(
            *verdict,
            *content_error,
            *form_error,
            *economy,
        );
        overall.add(*verdict, *content_error, *form_error, *economy);
    }
    // One final row per task id (gap-5 consistency gate): an
    // id that is both provider-error and scored means the log
    // and the data disagree (the 59/107 vs 60/108 class);
    // refuse instead of silently filtering either side.
    for id in &error_ids {
        if scored.contains_key(id) {
            return Err(format!(
                "{label}: task {id:?} has both a provider-error row and a \
                 scored row; one final row per id under the locked attrition \
                 rule — refusing to guess which is final"
            ));
        }
    }
    let provider_errors = error_ids.len() + provider_errors_without_id;
    Ok(ModelEntry {
        label: label.to_string(),
        note: note.to_string(),
        tracks,
        overall,
        provider_errors,
        provider_errors_without_id,
        unscored_rows,
        duplicates_collapsed,
        scored_ids: scored.keys().cloned().collect(),
    })
}

/// Comparability of the scored task-id sets across entries:
/// (same set for all, tasks scored by every entry, per-entry
/// (label, scored n, tasks only this entry scored)).
fn comparability(entries: &[ModelEntry]) -> (bool, usize, Vec<(String, usize, usize)>) {
    let sets: Vec<std::collections::BTreeSet<&str>> = entries
        .iter()
        .map(|e| e.scored_ids.iter().map(String::as_str).collect())
        .collect();
    let same = sets.windows(2).all(|w| w[0] == w[1]);
    let common = match sets.first() {
        None => 0,
        Some(first) => first
            .iter()
            .filter(|id| sets[1..].iter().all(|s| s.contains(*id)))
            .count(),
    };
    let per_model = entries
        .iter()
        .zip(&sets)
        .enumerate()
        .map(|(i, (e, set))| {
            let only = set
                .iter()
                .filter(|id| {
                    sets.iter()
                        .enumerate()
                        .all(|(j, s)| j == i || !s.contains(*id))
                })
                .count();
            (e.label.clone(), e.scored_ids.len(), only)
        })
        .collect();
    (same, common, per_model)
}

fn pct(x: Option<f64>) -> String {
    match x {
        // Non-finite is no data, never "NaN%" / "inf%".
        Some(v) if v.is_finite() => format!("{:.1}%", v * 100.0),
        _ => "—".to_string(),
    }
}

fn stats_cells(s: &TrackStats) -> String {
    if s.n == 0 {
        return "— | — | — | — | —".to_string();
    }
    let economy = match s.mean_economy() {
        Some(e) if e.is_finite() => format!("{e:.3}"),
        _ => "—".to_string(),
    };
    format!(
        "{} | {}/{} | {} | {} | {}",
        s.n,
        s.strict,
        s.n,
        s.content_perfect,
        pct(s.mean_content_error()),
        economy
    )
}

/// Render the leaderboard as Markdown: one section per model,
/// every track row first, overall last, caveats attached.
/// The overall row is never emitted without its tracks.
pub fn render_markdown(entries: &[ModelEntry]) -> String {
    let mut out = String::new();
    out.push_str("# Mizan leaderboard by track\n\n");
    out.push_str(
        "Results are split into capability tracks (branches) first; \
         the overall row is reported only alongside them, never as a \
         single merged number. A track shown as — has no scored \
         tasks yet (no data, not zero). Strict = verdict 1 (the \
         proven ideal exactly); content-perfect = content error 0.\n\n",
    );
    if entries.is_empty() {
        out.push_str("No models supplied: no data (not a zero score for anyone).\n");
        return out;
    }
    let (same_set, common, per_model) = comparability(entries);
    if entries.len() > 1 && !same_set {
        let detail: Vec<String> = per_model
            .iter()
            .map(|(label, n, only)| format!("{label} scored n={n} ({only} only in {label})"))
            .collect();
        out.push_str(&format!(
            "**Comparability warning:** the scored task sets differ \
             ({}; {common} task(s) scored by every model). Denominators \
             are unequal, so the overall rows below are NOT directly \
             comparable as one headline; compare per track and on the \
             common tasks only.\n\n",
            detail.join("; ")
        ));
    } else if entries.len() > 1 {
        out.push_str(&format!(
            "Comparability: every model scored the same {common} task(s); \
             denominators are equal.\n\n"
        ));
    }
    for e in entries {
        out.push_str(&format!("## {}\n\n", e.label));
        if !e.note.is_empty() {
            out.push_str(&format!("{}\n\n", e.note));
        }
        out.push_str(
            "| Track | Tasks | Strict | Content-perfect | Mean content error | Mean economy (READ) |\n\
             |---|---:|---:|---:|---:|---:|\n",
        );
        for track in Track::ALL {
            let s = &e.tracks[&track];
            out.push_str(&format!("| {} | {} |\n", track.label(), stats_cells(s)));
        }
        out.push_str(&format!(
            "| **Overall** | {} |\n\n",
            stats_cells(&e.overall)
        ));
        // Always stated, including zeros: a missing line must
        // never be read as "no provider errors happened".
        out.push_str(&format!(
            "Provider-error tasks never scored: {} ({} without a task id). \
             Unscored/raw rows: {}. Duplicate scored rows collapsed \
             (streaming + batch, identical): {}.\n\n",
            e.provider_errors,
            e.provider_errors_without_id,
            e.unscored_rows,
            e.duplicates_collapsed
        ));
    }
    out
}

fn stats_json(s: &TrackStats) -> String {
    let mean = |x: Option<f64>| match x {
        // Non-finite is null (no data): a bare NaN/inf token
        // would make the whole JSON object unparseable.
        Some(v) if v.is_finite() => format!("{v}"),
        _ => "null".to_string(),
    };
    format!(
        "{{\"n\":{},\"strict\":{},\"content_perfect\":{},\"mean_content_error\":{},\"mean_form_error\":{},\"mean_economy\":{}}}",
        s.n,
        s.strict,
        s.content_perfect,
        mean(s.mean_content_error()),
        mean(s.mean_form_error()),
        mean(s.mean_economy())
    )
}

/// Render the leaderboard as JSON with the same track split.
pub fn render_json(entries: &[ModelEntry]) -> String {
    let mut models = Vec::new();
    for e in entries {
        let tracks: Vec<String> = Track::ALL
            .iter()
            .map(|t| format!("\"{}\":{}", t.name(), stats_json(&e.tracks[t])))
            .collect();
        models.push(format!(
            "{{\"label\":{},\"note\":{},\"tracks\":{{{}}},\"overall\":{},\"provider_errors\":{},\"provider_errors_without_id\":{},\"unscored_rows\":{},\"duplicates_collapsed\":{},\"scored_task_ids\":[{}]}}",
            engine_core::json_str(&e.label),
            engine_core::json_str(&e.note),
            tracks.join(","),
            stats_json(&e.overall),
            e.provider_errors,
            e.provider_errors_without_id,
            e.unscored_rows,
            e.duplicates_collapsed,
            e.scored_ids
                .iter()
                .map(|id| engine_core::json_str(id))
                .collect::<Vec<_>>()
                .join(",")
        ));
    }
    let (same_set, common, per_model) = comparability(entries);
    let per_model_json: Vec<String> = per_model
        .iter()
        .map(|(label, n, only)| {
            format!(
                "{{\"label\":{},\"scored_n\":{},\"only_in_this_model\":{}}}",
                engine_core::json_str(label),
                n,
                only
            )
        })
        .collect();
    let comparability_json = if entries.is_empty() {
        "{\"status\":\"no_data\",\"same_scored_task_set\":null,\"common_scored_tasks\":0,\"per_model\":[]}".to_string()
    } else {
        format!(
            "{{\"status\":\"{}\",\"same_scored_task_set\":{},\"common_scored_tasks\":{},\"per_model\":[{}],\"warning\":{}}}",
            if same_set { "comparable" } else { "unequal_denominators" },
            same_set,
            common,
            per_model_json.join(","),
            if same_set {
                "null".to_string()
            } else {
                engine_core::json_str(
                    "scored task sets differ; overall rows are not directly comparable",
                )
            }
        )
    };
    format!(
        "{{\"leaderboard\":[{}],\"comparability\":{}}}",
        models.join(","),
        comparability_json
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE: &str = "\
{\"id\":\"sym25\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0}
{\"id\":\"sym25\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0}
{\"id\":\"sem_glyph_ya\",\"family\":\"semantic\",\"verdict\":0,\"content_error_rate\":0.25,\"form_error_rate\":0.25}
{\"id\":\"noise1\",\"family\":\"noise-channel\",\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0}
{\"id\":\"read1\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0,\"economy_score\":0.8}
{\"id\":\"cust1\",\"family\":\"custom\",\"verdict\":0,\"content_error_rate\":0.5,\"form_error_rate\":0.5}
{\"id\":\"comp1\",\"family\":\"compositional\",\"verdict\":0,\"content_error_rate\":0.1,\"form_error_rate\":0.1}
{\"id\":\"later\",\"family\":\"tiling\",\"error\":\"quota\",\"verdict\":null}
{\"id\":\"raw\",\"family\":\"tiling\",\"reply_verbatim\":\"...\"}
";

    #[test]
    fn tracks_partition_and_sum_to_overall() {
        let e = entry_from_jsonl("m", "note", SAMPLE).unwrap();
        assert_eq!(e.overall.n, 6);
        assert_eq!(e.overall.strict, 3);
        assert_eq!(e.duplicates_collapsed, 1);
        assert_eq!(e.provider_errors, 1);
        let n: usize = e.tracks.values().map(|s| s.n).sum();
        let strict: usize = e.tracks.values().map(|s| s.strict).sum();
        assert_eq!(n, e.overall.n);
        assert_eq!(strict, e.overall.strict);
        assert_eq!(e.tracks[&Track::Spatial2d].strict, 1);
        assert_eq!(e.tracks[&Track::GlyphDrawing].n, 1);
        assert_eq!(e.tracks[&Track::NoiseMultilingual].strict, 1);
        assert_eq!(e.tracks[&Track::ReadEconomy].mean_economy(), Some(0.8));
        let md = render_markdown(&[e]);
        assert!(md.contains("Spatial 2D"));
        assert!(md.contains("**Overall**"));
    }

    #[test]
    fn disagreeing_duplicates_are_loud() {
        let text = "\
{\"id\":\"a\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}
{\"id\":\"a\",\"family\":\"symmetry\",\"verdict\":0,\"content_error_rate\":1}
";
        assert!(entry_from_jsonl("m", "", text).is_err());
    }

    #[test]
    fn provenance_gate_refuses_legacy_and_nonunique_rows() {
        let legacy =
            "{\"id\":\"s\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}\n";
        assert!(entry_from_jsonl("m", "", legacy).is_ok());
        assert!(entry_from_jsonl_with_provenance("m", "", legacy, true).is_err());
        let nonunique = "{\"id\":\"s\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0,\"unique\":false}\n";
        assert!(entry_from_jsonl("m", "", nonunique).is_err());
        let proven = "{\"id\":\"s\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0,\"unique\":true,\"certificate_method\":\"propagation\",\"checker_id\":\"engine-uniqueness-v1\",\"answer_domain\":\"grid-rows\",\"equivalence\":\"exact-ideal\"}\n";
        assert!(entry_from_jsonl_with_provenance("m", "", proven, true).is_ok());
    }

    #[test]
    fn corrupt_and_provider_rows_are_never_silently_reinterpreted() {
        // Error + verdict: not a model failure, not dropped — loud.
        let both = "{\"id\":\"b\",\"family\":\"symmetry\",\"verdict\":0,\"content_error_rate\":1,\"error\":\"quota\"}\n";
        assert!(entry_from_jsonl("m", "", both).is_err());
        // Gap-5: provider-failed row with a verdict (Sol shape)
        // and an id both error and scored are refused.
        let failed = "{\"id\":\"b2\",\"family\":\"symmetry\",\"verdict\":0,\"content_error_rate\":1,\"finish_reason\":\"failed\"}\n";
        assert!(entry_from_jsonl("m", "", failed).is_err());
        let both_ids = "{\"id\":\"b3\",\"error\":\"quota\"}\n{\"id\":\"b3\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}\n";
        assert!(entry_from_jsonl("m", "", both_ids).is_err());
        // Only one of verdict/content_error: loud, not dropped.
        for row in [
            "{\"id\":\"d\",\"family\":\"symmetry\",\"verdict\":1}\n",
            "{\"id\":\"e\",\"family\":\"symmetry\",\"content_error_rate\":0}\n",
            "{\"id\":\"f\",\"family\":\"symmetry\",\"verdict\":true,\"content_error_rate\":0}\n",
            "{\"id\":\"g\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":9}\n",
            "{\"id\":\"h\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0,\"economy_score\":-1}\n",
            "[1,2,3]\n",
        ] {
            assert!(entry_from_jsonl("m", "", row).is_err(), "row: {row}");
        }
        // Error without id and raw rows are counted, not dropped.
        let text = "\
{\"family\":\"symmetry\",\"error\":\"quota\"}
{\"id\":\"c\",\"family\":\"symmetry\",\"error\":\"quota\"}
{\"id\":\"raw\",\"family\":\"tiling\",\"reply_verbatim\":\"...\"}
{\"id\":\"a\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}
";
        let e = entry_from_jsonl("m", "", text).unwrap();
        assert_eq!(e.provider_errors, 2);
        assert_eq!(e.provider_errors_without_id, 1);
        assert_eq!(e.unscored_rows, 1);
        assert_eq!(e.overall.n, 1);
        // Empty input: no data, never a zero score.
        let empty = entry_from_jsonl("m", "", "").unwrap();
        assert_eq!(empty.overall.n, 0);
        assert_eq!(empty.overall.mean_content_error(), None);
        assert!(render_markdown(&[empty]).contains("—"));
        assert!(render_markdown(&[]).contains("no data"));
        assert!(render_json(&[]).contains("\"status\":\"no_data\""));
    }

    #[test]
    fn duplicate_differing_in_any_scored_field_is_loud() {
        // Same verdict/content but different track/form/economy:
        // previously collapsed keeping the first row silently.
        let text = "\
{\"id\":\"a\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0}
{\"id\":\"a\",\"family\":\"noise-channel\",\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0.5,\"economy_score\":0.5}
";
        assert!(entry_from_jsonl("m", "", text).is_err());
    }

    #[test]
    fn unequal_denominators_carry_comparability_warning() {
        let a = entry_from_jsonl(
            "A",
            "",
            "{\"id\":\"x\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}\n{\"id\":\"y\",\"family\":\"symmetry\",\"verdict\":0,\"content_error_rate\":1}\n",
        )
        .unwrap();
        let b = entry_from_jsonl(
            "B",
            "",
            "{\"id\":\"x\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}\n",
        )
        .unwrap();
        let md = render_markdown(&[a.clone(), b.clone()]);
        assert!(md.contains("Comparability warning"), "{md}");
        assert!(md.contains("A scored n=2 (1 only in A)"), "{md}");
        assert!(md.contains("B scored n=1 (0 only in B)"), "{md}");
        let json = render_json(&[a, b]);
        assert!(
            json.contains("\"status\":\"unequal_denominators\""),
            "{json}"
        );
        assert!(json.contains("\"common_scored_tasks\":1"), "{json}");
        // Same task set: explicitly comparable, no warning.
        let c = entry_from_jsonl(
            "C",
            "",
            "{\"id\":\"x\",\"family\":\"symmetry\",\"verdict\":0,\"content_error_rate\":1}\n",
        )
        .unwrap();
        let b2 = entry_from_jsonl(
            "B",
            "",
            "{\"id\":\"x\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}\n",
        )
        .unwrap();
        let md = render_markdown(&[b2, c]);
        assert!(md.contains("denominators are equal"), "{md}");
        assert!(!md.contains("Comparability warning"), "{md}");
    }

    #[test]
    fn unknown_family_is_loud_and_empty_track_is_no_data() {
        let text = "{\"id\":\"x\",\"family\":\"mystery\",\"verdict\":1,\"content_error_rate\":0}\n";
        assert!(entry_from_jsonl("m", "", text).is_err());
        let e = entry_from_jsonl(
            "m",
            "",
            "{\"id\":\"s\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0}\n",
        )
        .unwrap();
        assert_eq!(e.tracks[&Track::NoiseMultilingual].n, 0);
        assert!(render_markdown(&[e]).contains("—"));
    }

    fn fnv1a(text: &str) -> u64 {
        let mut hash = 0xcbf2_9ce4_8422_2325u64;
        for byte in text.bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        hash
    }

    #[test]
    fn valid_data_render_fingerprint() {
        // Fixed synthetic valid set: markdown + JSON bytes must
        // not move when no-data handling changes.
        let a = entry_from_jsonl("A", "note", SAMPLE).unwrap();
        let b = entry_from_jsonl(
            "B",
            "",
            "{\"id\":\"sym25\",\"family\":\"symmetry\",\"verdict\":0,\"content_error_rate\":0.125,\"form_error_rate\":0.25}\n{\"id\":\"read1\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"economy_score\":0.75}\n",
        )
        .unwrap();
        let rendered = format!(
            "{}{}",
            render_markdown(&[a.clone(), b.clone()]),
            render_json(&[a, b])
        );
        assert_eq!(rendered.len(), 4725, "fingerprint len {}", rendered.len());
        assert_eq!(
            fnv1a(&rendered),
            0x92bb_7fa4_8d12_ffca,
            "fingerprint {:016x}",
            fnv1a(&rendered)
        );
    }

    #[test]
    fn nonfinite_sums_render_no_data_never_nan_or_inf() {
        // TrackStats fields are pub (forgeable plain data): a
        // NaN/inf sum must render as no-data, never "NaN%" in
        // markdown or a bare NaN/inf token (invalid JSON).
        for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            let stats = TrackStats {
                n: 2,
                strict: 1,
                content_perfect: 1,
                content_error_sum: bad,
                form_error_sum: bad,
                form_n: 2,
                economy_sum: bad,
                economy_n: 2,
            };
            assert_eq!(stats.mean_content_error(), None, "bad {bad}");
            assert_eq!(stats.mean_form_error(), None, "bad {bad}");
            assert_eq!(stats.mean_economy(), None, "bad {bad}");
            let mut e = entry_from_jsonl("m", "", "").unwrap();
            e.overall = stats;
            let md = render_markdown(&[e.clone()]);
            assert!(!md.contains("NaN") && !md.contains("inf%"), "{md}");
            let json = render_json(&[e]);
            assert!(json.contains("\"mean_content_error\":null"), "{json}");
            assert!(!json.contains("NaN") && !json.contains(":inf"), "{json}");
        }
        // Overflowed economy sum (finite rows, inf total) is
        // no-data too, not an infinite mean.
        let stats = TrackStats {
            economy_sum: f64::INFINITY,
            economy_n: 2,
            ..Default::default()
        };
        assert_eq!(stats.mean_economy(), None);
        assert_eq!(pct(Some(f64::NAN)), "—");
        assert_eq!(pct(Some(0.0)), "0.0%");
        assert_eq!(pct(Some(0.1234)), "12.3%");
    }
}
