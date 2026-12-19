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
//! and `economy_score` (READ) are used when present. Rows
//! without a numeric verdict/content error (raw replies,
//! provider errors) are not scored; provider-error rows are
//! counted separately. Duplicate scored rows for one task id
//! (streaming + batch re-score) collapse only when verdict and
//! content error agree exactly; a disagreement is a loud error,
//! never silently averaged.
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

    /// Mean content error rate, if any task was scored.
    pub fn mean_content_error(&self) -> Option<f64> {
        (self.n > 0).then(|| self.content_error_sum / self.n as f64)
    }

    /// Mean form error rate over rows carrying one.
    pub fn mean_form_error(&self) -> Option<f64> {
        (self.form_n > 0).then(|| self.form_error_sum / self.form_n as f64)
    }

    /// Mean READ economy score over rows carrying one.
    pub fn mean_economy(&self) -> Option<f64> {
        (self.economy_n > 0).then(|| self.economy_sum / self.economy_n as f64)
    }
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
    /// Provider-error rows (distinct task ids never scored).
    pub provider_errors: usize,
    /// Duplicate scored rows collapsed (streaming + batch).
    pub duplicates_collapsed: usize,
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
    // id -> (verdict, content_error, form_error, economy, track)
    type ScoredRow = (f64, f64, Option<f64>, Option<f64>, Track);
    let mut scored: BTreeMap<String, ScoredRow> = BTreeMap::new();
    let mut error_ids: Vec<String> = Vec::new();
    let mut duplicates_collapsed = 0usize;
    for (lineno, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let row = JsonValue::parse(line)
            .map_err(|e| format!("{label} line {}: bad JSON: {e}", lineno + 1))?;
        let id = row
            .get("id")
            .and_then(|v| v.as_str())
            .unwrap_or("")
            .to_string();
        let verdict = num(row.get("verdict"));
        let content_error = num(row.get("content_error_rate"));
        if row.get("error").is_some() && verdict.is_none() {
            if !id.is_empty() && !error_ids.contains(&id) {
                error_ids.push(id);
            }
            continue;
        }
        let (Some(verdict), Some(content_error)) = (verdict, content_error) else {
            continue; // raw reply row, not a scored row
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
        let form_error = num(row.get("form_error_rate"));
        let economy = num(row.get("economy_score"));
        match scored.get(&id) {
            Some(prev) => {
                if prev.0 != verdict || prev.1 != content_error {
                    return Err(format!(
                        "{label}: duplicate scored rows for {id:?} disagree \
                         (verdict {}/{}, content_error {}/{}); refusing to average",
                        prev.0, verdict, prev.1, content_error
                    ));
                }
                duplicates_collapsed += 1;
            }
            None => {
                scored.insert(id, (verdict, content_error, form_error, economy, track));
            }
        }
    }
    let mut tracks: BTreeMap<Track, TrackStats> = Track::ALL
        .iter()
        .map(|t| (*t, TrackStats::default()))
        .collect();
    let mut overall = TrackStats::default();
    for (verdict, content_error, form_error, economy, track) in scored.values() {
        tracks.get_mut(track).expect("all tracks pre-inserted").add(
            *verdict,
            *content_error,
            *form_error,
            *economy,
        );
        overall.add(*verdict, *content_error, *form_error, *economy);
    }
    // Provider errors only count ids that were never scored.
    let provider_errors = error_ids
        .iter()
        .filter(|id| !scored.contains_key(*id))
        .count();
    Ok(ModelEntry {
        label: label.to_string(),
        note: note.to_string(),
        tracks,
        overall,
        provider_errors,
        duplicates_collapsed,
    })
}

fn pct(x: Option<f64>) -> String {
    match x {
        Some(v) => format!("{:.1}%", v * 100.0),
        None => "—".to_string(),
    }
}

fn stats_cells(s: &TrackStats) -> String {
    if s.n == 0 {
        return "— | — | — | — | —".to_string();
    }
    let economy = match s.mean_economy() {
        Some(e) => format!("{e:.3}"),
        None => "—".to_string(),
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
        if e.provider_errors > 0 || e.duplicates_collapsed > 0 {
            out.push_str(&format!(
                "Provider-error tasks never scored: {}. Duplicate scored rows collapsed (streaming + batch, identical): {}.\n\n",
                e.provider_errors, e.duplicates_collapsed
            ));
        }
    }
    out
}

fn stats_json(s: &TrackStats) -> String {
    let mean = |x: Option<f64>| match x {
        Some(v) => format!("{v}"),
        None => "null".to_string(),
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
            "{{\"label\":{},\"note\":{},\"tracks\":{{{}}},\"overall\":{},\"provider_errors\":{},\"duplicates_collapsed\":{}}}",
            engine_core::json_str(&e.label),
            engine_core::json_str(&e.note),
            tracks.join(","),
            stats_json(&e.overall),
            e.provider_errors,
            e.duplicates_collapsed
        ));
    }
    format!("{{\"leaderboard\":[{}]}}", models.join(","))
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
}
