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
//!
//! Results-table validation (red/blue cycle 2, 2026-12-25):
//! row validation rejects duplicate JSON keys at any depth
//! (escaped duplicates included — the parser decodes keys
//! before comparison), economy outside [0, 1.25] (ruler v2),
//! verdict=1 with content_error != 0, economy > 0 with
//! verdict != 1, and economy on non-READ rows; official
//! (provenance-required) READ rows must carry economy.
//! Row-only validation still accepts a consistent forgery —
//! no row-only check can close that — so row-only mode is
//! diagnostic and must never headline. Official admission is
//! `validate_official_read_batch`: exact-once admission
//! against the expected task registry, registry-bound fields,
//! and every reply re-scored (verdict / partial content /
//! form / economy, tolerance 5.1e-7). General official
//! admission is `entry_from_official_batch`: exact-once
//! against a scorer-battery registry
//! (`crate::binding::official_registry`), every reply
//! re-scored, provider-error rows admitted only with
//! provider-failure error text + explicit
//! `usage_present:false` + no scored evidence, an attrition
//! lock on the provider-error fraction, and diagnostic
//! `headline:false` rows refused (red/blue 2026-12-26:
//! forged self-reported rows 200/200, relabelled failures
//! 100% on n=1). Per-task dumb floor:
//! adjusted content is computed per task against that task's
//! all-empty floor (`adjusted_content_per_task`); form is
//! never averaged into a composite.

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

/// Headline gate status for report printing (coordinator wiring
/// 2026-12-26): every required branch is checked through
/// `engine_audit::headline::require_current_headline` BEFORE any
/// leaderboard number is rendered. On any refusal the whole
/// report is labelled diagnostic / non-headline with the named
/// reasons; there is no path that prints a headline number
/// while the anticheat/memorization gate refuses (currently
/// 0/11 PASS, so every report is diagnostic -- the honest
/// state, not a bug).
///
/// Fields are private (A11, 2026-12-28): the only constructor
/// in the product is [`headline_status`], so a caller cannot
/// forge `HeadlineStatus { passing: 11, required: 11,
/// refusals: vec![] }` by struct literal and print an ALLOWED
/// banner the gate never granted. Counts are read through the
/// getters; `failing()` is derived from `refusals`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeadlineStatus {
    passing: usize,
    required: usize,
    refusals: Vec<(String, Vec<String>)>,
}

impl HeadlineStatus {
    /// Branches that obtained a headline permit.
    pub fn passing(&self) -> usize {
        self.passing
    }
    /// Branches required for a headline.
    pub fn required(&self) -> usize {
        self.required
    }
    /// `(branch, refusal reasons)` for every refused branch.
    pub fn refusals(&self) -> &[(String, Vec<String>)] {
        &self.refusals
    }
    /// Branches refused a headline permit (derived, never stored
    /// separately, so it cannot disagree with `refusals`).
    pub fn failing(&self) -> usize {
        self.refusals.len()
    }
    /// True only when every required branch passed.
    pub fn allowed(&self) -> bool {
        self.refusals.is_empty() && self.passing == self.required && self.required > 0
    }
    /// Report label: `headline` only on a full pass, else
    /// `diagnostic_non_headline`.
    pub fn label(&self) -> &'static str {
        if self.allowed() {
            "headline"
        } else {
            "diagnostic_non_headline"
        }
    }
}

/// Query the shipped anticheat/memorization registry branch by
/// branch. Fail-closed: unknown/refused branches land in
/// `refusals` with reasons, never silently dropped.
pub fn headline_status() -> HeadlineStatus {
    let mut passing = 0usize;
    let mut refusals = Vec::new();
    for branch in engine_audit::anticheat_gate::REQUIRED_BRANCHES {
        match engine_audit::headline::require_current_headline(branch) {
            Ok(permit) if permit.covers(branch) => passing += 1,
            Ok(_) => refusals.push((
                branch.to_string(),
                vec!["permit issued for a different branch".to_string()],
            )),
            Err(r) => refusals.push((branch.to_string(), r.reasons)),
        }
    }
    HeadlineStatus {
        passing,
        required: engine_audit::anticheat_gate::REQUIRED_BRANCHES.len(),
        refusals,
    }
}

/// One next-step sentence for a newcomer reading the report,
/// shared by the markdown banner and the JSON headline object
/// so the two formats cannot drift. A headline needs BOTH the
/// anticheat/memorization gate and branch-validity for every
/// branch -- anticheat alone never opens it.
fn headline_next_step(status: &HeadlineStatus) -> &'static str {
    if status.allowed() {
        "Next step: every required branch passed both the anticheat/memorization gate and branch-validity; quote the per-track rows beside any overall number, never the overall alone."
    } else {
        "Next step: read the per-track rows below as diagnostics only; a headline needs every branch to pass both the anticheat/memorization gate and branch-validity -- see the refusal reasons below."
    }
}

fn headline_banner_md(status: &HeadlineStatus) -> String {
    if status.allowed() {
        return format!(
            "**Headline status: ALLOWED (pass {}/{}, fail {}/{} branches; anticheat/memorization gate + branch-validity).**\n\n{}\n\n",
            status.passing(),
            status.required(),
            status.failing(),
            status.required(),
            headline_next_step(status)
        );
    }
    let mut out = format!(
        "**Headline status: REFUSED (pass {}/{}, fail {}/{} branches; anticheat/memorization gate + branch-validity) -- this report is diagnostic / non-headline. Do not quote any number below as a headline score.**\n\n{}\n\nRefusal reasons by branch:\n",
        status.passing(),
        status.required(),
        status.failing(),
        status.required(),
        headline_next_step(status)
    );
    for (branch, reasons) in status.refusals() {
        out.push_str(&format!("- `{branch}`: {}\n", reasons.join("; ")));
    }
    out.push('\n');
    out
}

fn headline_json(status: &HeadlineStatus) -> String {
    let refusals: Vec<String> = status
        .refusals()
        .iter()
        .map(|(branch, reasons)| {
            format!(
                "{{\"branch\":{},\"reasons\":[{}]}}",
                engine_core::json_str(branch),
                reasons
                    .iter()
                    .map(|r| engine_core::json_str(r))
                    .collect::<Vec<_>>()
                    .join(",")
            )
        })
        .collect();
    // Additive fields only (D10, 2026-12-28): failing_branches
    // and next_step are new; no existing key renamed/removed,
    // and both counts are derived from the gate status, never
    // written by hand.
    format!(
        "{{\"status\":\"{}\",\"label\":\"{}\",\"passing_branches\":{},\"required_branches\":{},\"failing_branches\":{},\"next_step\":{},\"refusals\":[{}]}}",
        if status.allowed() { "allowed" } else { "refused" },
        status.label(),
        status.passing(),
        status.required(),
        status.failing(),
        engine_core::json_str(headline_next_step(status)),
        refusals.join(",")
    )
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
        || fam.contains("crosslingual")
        || ext.contains("noise")
        || ext.contains("mixed")
        || ext.contains("crosslingual")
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

    /// Mean RAW content error rate, if any task was scored.
    /// Leaderboard rows are scalars (no ideal/candidate
    /// drawings), so no closeness vector (filled-F1/baselines/
    /// excess) can be computed here; renderers label this raw
    /// and unaccompanied explicitly (red measure 2026-12-26,
    /// H1). The vector itself is wired into the production
    /// scorer (`engine_verify::verify::verify_drawing`), where
    /// the drawing pair exists. A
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

/// Duplicate JSON keys at any depth are rejected (the parser
/// decodes escaped keys first, so `verd\\u0069ct` collides
/// with `verdict`). A duplicate-key row previously read the
/// forged last value (economy 999) silently.
fn reject_duplicate_keys(v: &JsonValue) -> Result<(), String> {
    match v {
        JsonValue::Obj(pairs) => {
            let mut seen: Vec<&str> = Vec::new();
            for (k, val) in pairs {
                if seen.contains(&k.as_str()) {
                    return Err(format!("duplicate JSON key {k:?}"));
                }
                seen.push(k.as_str());
                reject_duplicate_keys(val)?;
            }
            Ok(())
        }
        JsonValue::Arr(items) => {
            for item in items {
                reject_duplicate_keys(item)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// Per-task baseline-adjusted content:
/// clip((content - floor) / (1 - floor), -1, 1), where floor
/// is the all-empty content on the SAME task. All-empty
/// adjusted is exactly 0 on every task and therefore every
/// subset/family; a mean floor lets empty answers win on
/// high-empty-fraction subsets (red leak). Form floor is 1,
/// so form adjusted is undefined and form is never averaged
/// into a composite; composite = adjusted content only.
pub fn adjusted_content_per_task(content: f64, floor: f64) -> f64 {
    if !content.is_finite() || !floor.is_finite() || floor >= 1.0 {
        return 0.0;
    }
    ((content - floor) / (1.0 - floor)).clamp(-1.0, 1.0)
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
        reject_duplicate_keys(&row).map_err(|e| format!("{label} line {}: {e}", lineno + 1))?;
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
        let economy = match (optional_num("economy_score")?, optional_num("economy")?) {
            (Some(a), Some(b)) if a != b => {
                return Err(format!(
                    "{label} line {}: economy_score {a} and economy {b} disagree",
                    lineno + 1
                ));
            }
            (a, b) => a.or(b),
        };
        if let Some(e) = economy {
            if !e.is_finite() || !(0.0..=1.25).contains(&e) {
                return Err(format!(
                    "{label} line {}: economy {e} outside [0, 1.25] (ruler v2)",
                    lineno + 1
                ));
            }
            if track != Track::ReadEconomy {
                return Err(format!(
                    "{label} line {}: economy on a non-READ row; refusing admission",
                    lineno + 1
                ));
            }
            if e > 0.0 && verdict != 1.0 {
                return Err(format!(
                    "{label} line {}: economy {e} > 0 with verdict {verdict}; refusing admission",
                    lineno + 1
                ));
            }
        }
        if verdict == 1.0 && content_error != 0.0 {
            return Err(format!(
                "{label} line {}: verdict 1 with content_error_rate {content_error}; refusing admission",
                lineno + 1
            ));
        }
        if require_provenance && track == Track::ReadEconomy && economy.is_none() {
            return Err(format!(
                "{label} line {}: official READ row without economy; refusing admission                  (economy omission below the median was a red leak)",
                lineno + 1
            ));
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
    out.push_str(&headline_banner_md(&headline_status()));
    out.push_str(
        "Results are split into capability tracks (branches) first; \
         the overall row is reported only alongside them, never as a \
         single merged number. A track shown as — has no scored \
         tasks yet (no data, not zero). Strict = verdict 1 (the \
         proven ideal exactly); content-perfect = content error 0. \
         Mean content error below is RAW (empty answers score \
         well on mostly-empty ideals) and is NOT accompanied by \
         a closeness vector here: leaderboard rows are scalars \
         without the ideal/candidate drawings the vector needs. \
         Do not quote the raw mean as closeness; the vector \
         (filled-F1, baselines, excess) is published per task \
         by the scorer.\n\n",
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
            "| Track | Tasks | Strict | Content-perfect | Mean content error (RAW, no F1/baseline vector) | Mean economy (READ) |\n\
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
        "{{\"n\":{},\"strict\":{},\"content_perfect\":{},\"mean_content_error\":{},\"mean_content_error_kind\":\"raw_unaccompanied_no_closeness_vector\",\"closeness_vector\":\"unavailable_scalar_rows_no_drawings\",\"mean_form_error\":{},\"mean_economy\":{}}}",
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
        "{{\"headline\":{},\"leaderboard\":[{}],\"comparability\":{}}}",
        headline_json(&headline_status()),
        models.join(","),
        comparability_json
    )
}

/// One expected task in the official READ registry: every
/// row field is bound to this entry, never trusted from the
/// row itself.
#[derive(Clone, Debug)]
pub struct OfficialReadEntry {
    /// Registry family name (must be a READ family).
    pub family: String,
    /// Drawing width.
    pub width: usize,
    /// Drawing height.
    pub height: usize,
    /// Certificate method bound to this task.
    pub certificate_method: String,
    /// Checker id bound to this task.
    pub checker_id: String,
    /// Answer domain bound to this task.
    pub answer_domain: String,
    /// Equivalence bound to this task.
    pub equivalence: String,
    /// The task whose ideal the reply is re-scored against.
    pub task: engine_core::program::Task,
}

const OFFICIAL_READ_FIELDS: [&str; 14] = [
    "id",
    "family",
    "verdict",
    "content_error_rate",
    "form_error_rate",
    "economy_score",
    "unique",
    "certificate_method",
    "checker_id",
    "answer_domain",
    "equivalence",
    "width",
    "height",
    "reply",
];

/// Official READ leaderboard admission (the only headline
/// admission; row-only validation is diagnostic). Exact-once
/// batch against the expected registry: duplicate replay,
/// selective omission and extra rows reject the whole batch.
/// Every field is required and bound to the registry entry,
/// unknown/nested fields and duplicate keys are rejected,
/// and the raw reply is re-scored for verdict, partial
/// content, form and economy (tolerance 5.1e-7, half a
/// 6-decimal ulp). Honest incorrect rows with true partial
/// content are accepted. Returns the admitted row count.
pub fn validate_official_read_batch(
    text: &str,
    registry: &BTreeMap<String, OfficialReadEntry>,
) -> Result<usize, String> {
    let mut seen: Vec<String> = Vec::new();
    for (lineno, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let at = format!("official batch line {}", lineno + 1);
        let row = JsonValue::parse(line).map_err(|e| format!("{at}: bad JSON: {e}"))?;
        reject_duplicate_keys(&row).map_err(|e| format!("{at}: {e}"))?;
        let JsonValue::Obj(pairs) = &row else {
            return Err(format!("{at}: row is not a JSON object"));
        };
        for (k, v) in pairs {
            if !OFFICIAL_READ_FIELDS.contains(&k.as_str()) {
                return Err(format!(
                    "{at}: unknown field {k:?}; refusing official admission"
                ));
            }
            if matches!(v, JsonValue::Obj(_) | JsonValue::Arr(_)) {
                return Err(format!(
                    "{at}: nested field {k:?}; refusing official admission"
                ));
            }
        }
        let id = row
            .get("id")
            .and_then(|v| v.as_str())
            .ok_or_else(|| format!("{at}: missing id"))?
            .to_string();
        let entry = registry
            .get(&id)
            .ok_or_else(|| format!("{at}: id {id:?} not in the expected registry (extra row)"))?;
        if seen.contains(&id) {
            return Err(format!(
                "{at}: duplicate row for {id:?}; exact-once admission refuses the batch"
            ));
        }
        seen.push(id.clone());
        let str_field = |key: &str| -> Result<&str, String> {
            row.get(key)
                .and_then(|v| v.as_str())
                .ok_or_else(|| format!("{at}: missing/non-string {key}"))
        };
        let num_field = |key: &str| -> Result<f64, String> {
            num(row.get(key)).ok_or_else(|| format!("{at}: missing/non-numeric {key}"))
        };
        if str_field("family")? != entry.family {
            return Err(format!(
                "{at}: family spoof for {id:?}; refusing official admission"
            ));
        }
        if !matches!(row.get("unique"), Some(JsonValue::Bool(true))) {
            return Err(format!("{at}: unique is not true for {id:?}"));
        }
        for (key, bound) in [
            ("certificate_method", &entry.certificate_method),
            ("checker_id", &entry.checker_id),
            ("answer_domain", &entry.answer_domain),
            ("equivalence", &entry.equivalence),
        ] {
            if str_field(key)? != bound.as_str() {
                return Err(format!(
                    "{at}: {key} does not match the registry for {id:?}; refusing official admission"
                ));
            }
        }
        if num_field("width")? != entry.width as f64 || num_field("height")? != entry.height as f64
        {
            return Err(format!(
                "{at}: width/height do not match the registry for {id:?}"
            ));
        }
        let reply = str_field("reply")?;
        let score = engine_text::description::score_read_ruler_v2(&entry.task, reply);
        let tol = 5.1e-7;
        let verdict = num_field("verdict")?;
        let expected_verdict = if score.correct { 1.0 } else { 0.0 };
        if verdict != expected_verdict {
            return Err(format!(
                "{at}: claimed verdict {verdict} != re-scored {expected_verdict} for {id:?}"
            ));
        }
        for (key, expected) in [
            ("content_error_rate", score.content_error),
            ("form_error_rate", score.form_error),
            ("economy_score", score.economy),
        ] {
            let claimed = num_field(key)?;
            if !claimed.is_finite() || (claimed - expected).abs() > tol {
                return Err(format!(
                    "{at}: claimed {key} {claimed} != re-scored {expected} for {id:?}; \
                     refusing official admission"
                ));
            }
        }
        if !(0.0..=1.25).contains(&score.economy) {
            return Err(format!(
                "{at}: re-scored economy out of [0, 1.25] for {id:?}"
            ));
        }
    }
    if seen.len() != registry.len() {
        return Err(format!(
            "official batch has {} rows for {} expected tasks; selective omission \
             refuses the whole batch",
            seen.len(),
            registry.len()
        ));
    }
    Ok(seen.len())
}

/// One expected task in the general official registry
/// (built from a scorer battery file by
/// `crate::binding::official_registry`): every row field is
/// bound to this entry and every claimed score is re-scored
/// from the raw reply, never trusted.
#[derive(Clone, Debug)]
pub struct OfficialEntry {
    /// Registry family name (row must claim exactly this).
    pub family: String,
    /// Extension name when re-scoring regenerates the task
    /// from `seed` + `params` through the registry gate.
    pub extension: Option<String>,
    /// Generator seed bound to this task.
    pub seed: Option<u64>,
    /// Generator params bound to this task.
    pub params: Vec<(String, String)>,
    /// Exact prompt bound to this task; a regenerated task
    /// whose prompt differs refuses the batch.
    pub prompt: String,
    /// Text ideal bound to this task (extension route: the
    /// regenerated ideal must equal it).
    pub ideal: Option<String>,
    /// Grid ideal rows (core route: reply re-scored against
    /// these rows directly).
    pub ideal_rows: Option<Vec<String>>,
    /// Certificate method bound to this task.
    pub certificate_method: String,
    /// Checker id bound to this task.
    pub checker_id: String,
    /// Answer domain bound to this task.
    pub answer_domain: String,
    /// Equivalence bound to this task.
    pub equivalence: String,
}

/// Official registry: canonical task refs plus unambiguous
/// legacy aliases (`<family>:<seed>`) resolving to them.
/// Exact-once admission counts canonical refs, so an alias
/// row and a canonical row for one task are a duplicate,
/// never two admissions.
#[derive(Clone, Debug, Default)]
pub struct OfficialRegistry {
    /// Canonical ref -> bound entry.
    pub entries: BTreeMap<String, OfficialEntry>,
    /// Alias -> canonical ref.
    pub aliases: BTreeMap<String, String>,
}

/// Outcome counts of an admitted official batch.
#[derive(Clone, Debug, PartialEq)]
pub struct OfficialBatchStats {
    /// Expected tasks in the registry.
    pub expected: usize,
    /// Rows re-scored from a raw reply.
    pub scored: usize,
    /// Rows admitted as provider-error no-data.
    pub provider_errors: usize,
    /// Strict solves among re-scored rows.
    pub strict: usize,
}

/// Provider-failure markers, mirroring
/// `mizan-runner-core::PROVIDER_FAILURE_MARKERS` (the runner
/// crate is not a dependency of this crate; keep the two
/// lists identical — a marker present in one and absent in
/// the other would let a row classify differently in the
/// runner and at admission).
const PROVIDER_FAILURE_MARKERS: [&str; 11] = [
    "429",
    "502",
    "503",
    "504",
    "rate limit",
    "too many requests",
    "quota",
    "service temporarily unavailable",
    "service unavailable",
    "bad gateway",
    "gateway timeout",
];

fn is_provider_failure_text(err: &str) -> bool {
    let low = err.to_lowercase();
    PROVIDER_FAILURE_MARKERS.iter().any(|m| low.contains(m))
}

const OFFICIAL_FIELDS: [&str; 15] = [
    "id",
    "family",
    "reply",
    "verdict",
    "content_error_rate",
    "form_error_rate",
    "unique",
    "certificate_method",
    "checker_id",
    "answer_domain",
    "equivalence",
    "error",
    "finish_reason",
    "usage_present",
    "headline",
];

/// Re-score one reply against a bound entry. Extension
/// route regenerates the certified task from seed+params
/// and refuses if prompt/ideal differ from the scorer file
/// (the scorer file, not the generator's current output,
/// is what the executor was shown); grid route scores
/// against the bound ideal rows (verdict 1 iff the reply
/// equals the ideal modulo line whitespace; content error
/// is the mismatched-cell fraction; form error is the
/// row-count/width defect fraction, capped at 1).
fn rescore_official(
    registry: &engine_extensions::extension::Registry,
    entry: &OfficialEntry,
    reply: &str,
) -> Result<(f64, f64, f64), String> {
    if let (Some(name), Some(seed)) = (&entry.extension, entry.seed) {
        let task = registry.generate_task(name, seed, &entry.params)?;
        if task.prompt != entry.prompt {
            return Err(format!(
                "regenerated prompt for {name:?} seed {seed} differs from the scorer file; refusing official admission"
            ));
        }
        if let Some(ideal) = &entry.ideal {
            if &task.ideal != ideal {
                return Err(format!(
                    "regenerated ideal for {name:?} seed {seed} differs from the scorer file; refusing official admission"
                ));
            }
        }
        let score = registry.score_task(name, &task, reply)?;
        return Ok((
            score.verdict,
            score.content_error_rate(),
            score.form_error_rate(),
        ));
    }
    if let Some(ideal_rows) = &entry.ideal_rows {
        let lines: Vec<&str> = reply
            .lines()
            .map(|l| l.trim())
            .filter(|l| !l.is_empty())
            .collect();
        let height = ideal_rows.len();
        let width = ideal_rows.first().map(|r| r.chars().count()).unwrap_or(0);
        let total = (width * height).max(1);
        let mut matched = 0usize;
        let mut form_issues = lines.len().abs_diff(height);
        for (y, ideal_row) in ideal_rows.iter().enumerate() {
            let line: Vec<char> = lines
                .get(y)
                .map(|l| l.chars().collect())
                .unwrap_or_default();
            if line.len() != width {
                form_issues += 1;
            }
            for (x, cell) in ideal_row.chars().enumerate() {
                if line.get(x) == Some(&cell) {
                    matched += 1;
                }
            }
        }
        let verdict = if lines.len() == height
            && lines
                .iter()
                .zip(ideal_rows)
                .all(|(line, ideal)| *line == ideal.as_str())
        {
            1.0
        } else {
            0.0
        };
        let content_error = 1.0 - matched as f64 / total as f64;
        let form_error = (form_issues as f64 / height.max(1) as f64).min(1.0);
        return Ok((verdict, content_error, form_error));
    }
    Err(format!(
        "official entry for family {:?} has no re-score route (needs extension+seed or ideal_rows)",
        entry.family
    ))
}

/// Official leaderboard admission for a general battery
/// (red/blue 2026-12-26: self-reported rows forged 200/200
/// even with provenance required; relabelling failures as
/// provider errors gave 100% on n=1; diagnostic
/// headline=false rows were accepted). Exact-once batch
/// against the scorer registry:
///
/// * every registry task appears exactly once, as a scored
///   row or a provider-error row; extra, duplicate or
///   missing rows refuse the whole batch;
/// * scored rows carry the raw `reply`; verdict, content
///   error and form error are re-scored from it (tolerance
///   5.1e-7) and every provenance field must equal the
///   registry binding — a consistent forgery with a wrong
///   reply, or a right reply with inflated claimed scores,
///   refuses;
/// * provider-error rows must prove provider failure, not
///   merely claim it: non-empty `error` classifying as a
///   provider failure (429/quota/5xx markers), explicit
///   `usage_present:false` (locked attrition rule: empty
///   with usage is a true zero, provider failure without
///   usage is no-data), and no reply/verdict/content — a
///   relabelled failure carrying its reply, or an error
///   text that is not a provider failure, refuses;
/// * attrition lock: provider errors above
///   `max_provider_error_fraction` of the batch refuse
///   official admission outright (1 pass + 199 relabelled
///   errors is not a headline at any claimed error text);
///   the bound is an operator predeclared parameter,
///   defaulting at the CLI to 0.5;
/// * a row declaring `headline:false` (diagnostic) refuses;
///   unknown/nested/duplicate fields refuse.
///
/// Returns the admitted counts plus the model entry built
/// from re-scored values only. Row-only
/// [`entry_from_jsonl_with_provenance`] remains diagnostic.
pub fn entry_from_official_batch(
    label: &str,
    note: &str,
    text: &str,
    registry: &OfficialRegistry,
    max_provider_error_fraction: f64,
) -> Result<(ModelEntry, OfficialBatchStats), String> {
    if !(0.0..=1.0).contains(&max_provider_error_fraction) {
        return Err(format!(
            "max_provider_error_fraction {max_provider_error_fraction} outside [0, 1]"
        ));
    }
    if registry.entries.is_empty() {
        return Err("official batch: empty registry admits nothing".into());
    }
    let extension_registry = engine_extensions::extension::Registry::with_builtins();
    let mut seen: Vec<String> = Vec::new();
    let mut tracks: BTreeMap<Track, TrackStats> = Track::ALL
        .iter()
        .map(|t| (*t, TrackStats::default()))
        .collect();
    let mut overall = TrackStats::default();
    let (mut scored, mut provider_errors, mut strict) = (0usize, 0usize, 0usize);
    let mut scored_ids: Vec<String> = Vec::new();
    for (lineno, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let at = format!("{label} official line {}", lineno + 1);
        let row = JsonValue::parse(line).map_err(|e| format!("{at}: bad JSON: {e}"))?;
        reject_duplicate_keys(&row).map_err(|e| format!("{at}: {e}"))?;
        let JsonValue::Obj(pairs) = &row else {
            return Err(format!("{at}: row is not a JSON object"));
        };
        for (k, v) in pairs {
            if !OFFICIAL_FIELDS.contains(&k.as_str()) {
                return Err(format!(
                    "{at}: unknown field {k:?}; refusing official admission"
                ));
            }
            if matches!(v, JsonValue::Obj(_) | JsonValue::Arr(_)) {
                return Err(format!(
                    "{at}: nested field {k:?}; refusing official admission"
                ));
            }
        }
        if matches!(row.get("headline"), Some(JsonValue::Bool(false))) {
            return Err(format!(
                "{at}: diagnostic headline=false row; refusing official admission"
            ));
        }
        let raw_id = row
            .get("id")
            .and_then(|v| v.as_str())
            .ok_or_else(|| format!("{at}: missing id"))?;
        let canonical = if registry.entries.contains_key(raw_id) {
            raw_id.to_string()
        } else if let Some(target) = registry.aliases.get(raw_id) {
            target.clone()
        } else {
            return Err(format!(
                "{at}: id {raw_id:?} not in the scorer registry (extra row); refusing official admission"
            ));
        };
        if seen.contains(&canonical) {
            return Err(format!(
                "{at}: duplicate row for {canonical:?}; exact-once admission refuses the batch"
            ));
        }
        seen.push(canonical.clone());
        let entry = &registry.entries[&canonical];
        let str_field = |key: &str| -> Result<&str, String> {
            row.get(key)
                .and_then(|v| v.as_str())
                .ok_or_else(|| format!("{at}: missing/non-string {key}"))
        };
        if str_field("family")? != entry.family {
            return Err(format!(
                "{at}: family does not match the scorer registry for {canonical:?}; refusing official admission"
            ));
        }
        let has_error = match row.get("error") {
            Some(JsonValue::Null) | None => false,
            Some(JsonValue::Str(s)) => !s.trim().is_empty(),
            Some(_) => true,
        };
        if has_error {
            // Provider-error admission: prove it, carry no
            // scored evidence, stay under the attrition lock
            // (checked after the batch is counted).
            let error = str_field("error")?;
            if !is_provider_failure_text(error) {
                return Err(format!(
                    "{at}: error {error:?} does not classify as a provider failure (429/quota/5xx); a relabelled model failure is not no-data — refusing official admission"
                ));
            }
            if !matches!(row.get("usage_present"), Some(JsonValue::Bool(false))) {
                return Err(format!(
                    "{at}: provider-error row without explicit usage_present:false; locked attrition rule needs the usage evidence — refusing official admission"
                ));
            }
            for key in ["reply", "verdict", "content_error_rate", "form_error_rate"] {
                if !matches!(row.get(key), None | Some(JsonValue::Null)) {
                    return Err(format!(
                        "{at}: provider-error row carries {key}; a failure with a reply/scores is a scored row, not no-data — refusing official admission"
                    ));
                }
            }
            provider_errors += 1;
            continue;
        }
        // Scored row: provenance bound, reply re-scored.
        if !matches!(row.get("unique"), Some(JsonValue::Bool(true))) {
            return Err(format!("{at}: unique is not true for {canonical:?}"));
        }
        for (key, bound) in [
            ("certificate_method", &entry.certificate_method),
            ("checker_id", &entry.checker_id),
            ("answer_domain", &entry.answer_domain),
            ("equivalence", &entry.equivalence),
        ] {
            if str_field(key)? != bound.as_str() {
                return Err(format!(
                    "{at}: {key} does not match the scorer registry for {canonical:?}; refusing official admission"
                ));
            }
        }
        let reply = str_field("reply")?;
        let (verdict, content_error, form_error) =
            rescore_official(&extension_registry, entry, reply)
                .map_err(|e| format!("{at}: {e}"))?;
        let tol = 5.1e-7;
        for (key, expected) in [
            ("verdict", verdict),
            ("content_error_rate", content_error),
            ("form_error_rate", form_error),
        ] {
            let claimed =
                num(row.get(key)).ok_or_else(|| format!("{at}: missing/non-numeric {key}"))?;
            if !claimed.is_finite() || (claimed - expected).abs() > tol {
                return Err(format!(
                    "{at}: claimed {key} {claimed} != re-scored {expected} for {canonical:?}; refusing official admission"
                ));
            }
        }
        let track = track_of(&entry.family, &canonical, entry.extension.as_deref())
            .map_err(|e| format!("{at}: {e}"))?;
        tracks
            .get_mut(&track)
            .expect("all tracks pre-inserted")
            .add(verdict, content_error, Some(form_error), None);
        overall.add(verdict, content_error, Some(form_error), None);
        scored += 1;
        scored_ids.push(canonical.clone());
        if verdict == 1.0 {
            strict += 1;
        }
    }
    if seen.len() != registry.entries.len() {
        return Err(format!(
            "official batch has {} rows for {} expected tasks; selective omission refuses the whole batch",
            seen.len(),
            registry.entries.len()
        ));
    }
    let fraction = provider_errors as f64 / registry.entries.len() as f64;
    if fraction > max_provider_error_fraction {
        return Err(format!(
            "official batch attrition lock: {provider_errors}/{} provider-error rows ({:.1}%) exceeds the predeclared bound {:.1}%; a mostly-missing denominator is not a headline — refusing official admission",
            registry.entries.len(),
            fraction * 100.0,
            max_provider_error_fraction * 100.0
        ));
    }
    let stats = OfficialBatchStats {
        expected: registry.entries.len(),
        scored,
        provider_errors,
        strict,
    };
    let entry = ModelEntry {
        label: label.to_string(),
        note: note.to_string(),
        tracks,
        overall,
        provider_errors,
        provider_errors_without_id: 0,
        unscored_rows: 0,
        duplicates_collapsed: 0,
        scored_ids: {
            scored_ids.sort();
            scored_ids
        },
    };
    Ok((entry, stats))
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
    fn headline_gate_refusal_labels_report_diagnostic() {
        // Coordinator wiring 2026-12-26: rendering must consult
        // require_current_headline per branch first. Current
        // registry is 0/11, so both formats must say REFUSED /
        // diagnostic with per-branch reasons, never headline.
        let status = headline_status();
        assert_eq!(status.required(), 11);
        assert_eq!(
            status.passing(),
            0,
            "registry changed: update this test deliberately"
        );
        assert_eq!(status.refusals().len(), 11);
        assert_eq!(status.failing(), 11);
        assert!(!status.allowed());
        assert_eq!(status.label(), "diagnostic_non_headline");
        assert!(status.refusals().iter().all(|(_, r)| !r.is_empty()));
        let e = entry_from_jsonl("m", "note", SAMPLE).unwrap();
        let md = render_markdown(std::slice::from_ref(&e));
        // D10 (2026-12-28): explicit derived pass AND fail
        // counts plus a next-step line naming both gates.
        assert!(
            md.contains(&format!(
                "Headline status: REFUSED (pass {}/{}, fail {}/{}",
                status.passing(),
                status.required(),
                status.failing(),
                status.required()
            )),
            "{md}"
        );
        assert!(md.contains("diagnostic / non-headline"), "{md}");
        assert!(md.contains("Next step:"), "{md}");
        assert!(
            md.contains("anticheat/memorization gate and branch-validity"),
            "{md}"
        );
        for branch in engine_audit::anticheat_gate::REQUIRED_BRANCHES {
            assert!(
                md.contains(&format!("`{branch}`:")),
                "missing {branch} reasons"
            );
        }
        let json = render_json(std::slice::from_ref(&e));
        assert!(
            json.contains("\"headline\":{\"status\":\"refused\""),
            "{json}"
        );
        assert!(
            json.contains("\"label\":\"diagnostic_non_headline\""),
            "{json}"
        );
        assert!(json.contains("\"passing_branches\":0"), "{json}");
        assert!(json.contains("\"required_branches\":11"), "{json}");
        // Additive D10 fields; old keys above stay intact and
        // the whole document still parses as JSON.
        assert!(json.contains("\"failing_branches\":11"), "{json}");
        assert!(json.contains("\"next_step\":\"Next step:"), "{json}");
        assert!(json.contains("branch-validity"), "{json}");
        assert!(JsonValue::parse(&json).is_ok(), "{json}");
        // Empty report is still labelled, never a silent headline.
        assert!(render_markdown(&[]).contains("REFUSED (pass 0/11, fail 11/11"));
        assert!(render_json(&[]).contains("\"status\":\"refused\""));
    }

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

    use engine_core::fnv1a;

    #[test]
    fn valid_data_render_fingerprint() {
        // Fixed synthetic valid set: markdown + JSON bytes must
        // not move when no-data handling changes. Length/hash
        // re-baselined 2026-12-26 for the headline-refusal banner
        // + JSON headline object (0/11, per-branch reasons), and
        // again 2026-12-26 (worker D, H1) for the explicit RAW /
        // no-closeness-vector labelling of mean content error.
        // Re-baselined 2026-12-30 (diagnostic banner/render growth, labels asserted above); previously 2026-12-28 (Track D gate 1) after a
        // line-by-line diff audit: before-D render was already
        // 43407 (C branch-validity refusal reasons had grown
        // the banner past the 35369 pin -- declared C debt, red
        // before D); D10 then added only the derived
        // pass/fail counts + next-step line in markdown and
        // the additive failing_branches/next_step JSON fields.
        // Synthetic data rows/numbers were deep-equal in the
        // audit; nothing else moved.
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
        // H1: raw mean is labelled raw/unaccompanied in both
        // renderers, never published as bare closeness.
        assert!(rendered.contains("Mean content error (RAW, no F1/baseline vector)"));
        assert!(rendered.contains("raw_unaccompanied_no_closeness_vector"));
        assert!(rendered.contains("unavailable_scalar_rows_no_drawings"));
        assert_eq!(rendered.len(), 48455, "fingerprint len {}", rendered.len());
        assert_eq!(
            fnv1a(&rendered),
            0x089c_356d_4be9_51b9,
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
            let md = render_markdown(std::slice::from_ref(&e));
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

    #[test]
    fn results_table_forgery_probes_rejected() {
        for row in [
            // duplicate key (plain + escaped): forged last value
            "{\"id\":\"r\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"economy_score\":0.5,\"economy_score\":999}\n",
            "{\"id\":\"r\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"economy_score\":0.5,\"economy\\u005fscore\":999}\n",
            "{\"id\":\"r\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"economy_score\":999}\n",
            "{\"id\":\"r\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0.5,\"economy_score\":0.5}\n",
            "{\"id\":\"r\",\"family\":\"read\",\"verdict\":0,\"content_error_rate\":0.5,\"economy_score\":0.5}\n",
            "{\"id\":\"r\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0,\"economy_score\":0.5}\n",
            "{\"id\":\"r\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"unique\":false,\"x\":{\"unique\":true}}\n",
        ] {
            assert!(entry_from_jsonl("m", "", row).is_err(), "row: {row}");
        }
        // Official READ row without economy refused; legacy ok.
        let no_econ = "{\"id\":\"r\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":0,\"unique\":true,\"certificate_method\":\"propagation\",\"checker_id\":\"engine-uniqueness-v1\",\"answer_domain\":\"description\",\"equivalence\":\"exact-regeneration\"}\n";
        assert!(entry_from_jsonl("m", "", no_econ).is_ok());
        assert!(entry_from_jsonl_with_provenance("m", "", no_econ, true).is_err());
        // Per-task floor: all-empty adjusted exactly 0.
        assert_eq!(adjusted_content_per_task(0.43, 0.43), 0.0);
        assert_eq!(adjusted_content_per_task(1.0, 0.43), 1.0);
        assert!(adjusted_content_per_task(0.0, 0.43) < 0.0);
    }

    #[test]
    fn official_read_batch_exact_once_and_rescored() {
        use engine_core::blocks::{Block, Drawing};
        use engine_core::program::{Rule, Task};
        let ideal = Drawing::from_cells(
            3,
            3,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(1, 0, "red", "*"),
                Block::new(1, 1, "red", "*"),
                Block::new(0, 2, "red", "*"),
                Block::new(1, 2, "red", "*"),
            ],
        );
        let task = Task::new(
            "read0",
            1,
            3,
            3,
            "line",
            "constrained",
            vec!["*".into()],
            vec!["red".into()],
            vec![Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "5"),
                    ("op", "=="),
                ],
            )],
            ideal,
        );
        let reply = engine_text::dsl::encode_optimal(&task.ideal).unwrap().text;
        let score = engine_text::description::score_read_ruler_v2(&task, &reply);
        assert!(score.correct);
        let mut registry = BTreeMap::new();
        registry.insert(
            "read0".to_string(),
            OfficialReadEntry {
                family: "read".into(),
                width: 3,
                height: 3,
                certificate_method: "propagation".into(),
                checker_id: "engine-uniqueness-v1".into(),
                answer_domain: "description".into(),
                equivalence: "exact-regeneration".into(),
                task: task.clone(),
            },
        );
        let esc = reply.replace('\\', "\\\\").replace('\n', "\\n");
        let honest = format!(
            "{{\"id\":\"read0\",\"family\":\"read\",\"verdict\":1,\"content_error_rate\":{:.6},\"form_error_rate\":{:.6},\"economy_score\":{:.6},\"unique\":true,\"certificate_method\":\"propagation\",\"checker_id\":\"engine-uniqueness-v1\",\"answer_domain\":\"description\",\"equivalence\":\"exact-regeneration\",\"width\":3,\"height\":3,\"reply\":\"{esc}\"}}\n",
            score.content_error, score.form_error, score.economy
        );
        assert_eq!(validate_official_read_batch(&honest, &registry).unwrap(), 1);
        // Honest-incorrect: empty taught reply, true partial
        // content (5 filled of 9), verdict 0, economy 0.
        let incorrect = format!(
            "{{\"id\":\"read0\",\"family\":\"read\",\"verdict\":0,\"content_error_rate\":{:.6},\"form_error_rate\":0.000000,\"economy_score\":0.000000,\"unique\":true,\"certificate_method\":\"propagation\",\"checker_id\":\"engine-uniqueness-v1\",\"answer_domain\":\"description\",\"equivalence\":\"exact-regeneration\",\"width\":3,\"height\":3,\"reply\":\"SIZE 3 3\\nFILL .\\nEND\"}}\n",
            5.0 / 9.0
        );
        assert_eq!(
            validate_official_read_batch(&incorrect, &registry).unwrap(),
            1
        );
        // Forged economy, duplicate replay, omission, extra,
        // family spoof, consistent forgery without true reply.
        let forged = honest.replace(&format!("{:.6}", score.economy), "1.250000");
        if forged != honest {
            assert!(validate_official_read_batch(&forged, &registry).is_err());
        }
        assert!(validate_official_read_batch(&format!("{honest}{honest}"), &registry).is_err());
        assert!(validate_official_read_batch("", &registry).is_err());
        let extra = honest.replace("read0", "readX");
        assert!(validate_official_read_batch(&extra, &registry).is_err());
        let spoof = honest.replace("\"family\":\"read\"", "\"family\":\"symmetry\"");
        assert!(validate_official_read_batch(&spoof, &registry).is_err());
        let no_reply = honest.replace(&esc, "SIZE 3 3\\nFILL blue o\\nEND");
        assert!(validate_official_read_batch(&no_reply, &registry).is_err());
    }

    fn official_grid_registry(n: usize) -> OfficialRegistry {
        let mut entries = BTreeMap::new();
        for i in 0..n {
            entries.insert(
                format!("t-{i}"),
                OfficialEntry {
                    family: "symmetry".into(),
                    extension: None,
                    seed: Some(i as u64),
                    params: Vec::new(),
                    prompt: format!("draw task {i}"),
                    ideal: None,
                    ideal_rows: Some(vec!["AB".into(), "CD".into()]),
                    certificate_method: "propagation".into(),
                    checker_id: "engine-uniqueness-v1".into(),
                    answer_domain: "grid-rows".into(),
                    equivalence: "exact-ideal".into(),
                },
            );
        }
        OfficialRegistry {
            entries,
            aliases: BTreeMap::new(),
        }
    }

    fn official_row(id: &str, reply: &str, verdict: f64, content: f64, form: f64) -> String {
        format!(
            "{{\"id\":\"{id}\",\"family\":\"symmetry\",\"reply\":{},\"verdict\":{verdict},\"content_error_rate\":{content},\"form_error_rate\":{form},\"unique\":true,\"certificate_method\":\"propagation\",\"checker_id\":\"engine-uniqueness-v1\",\"answer_domain\":\"grid-rows\",\"equivalence\":\"exact-ideal\"}}",
            engine_core::json_str(reply)
        )
    }

    #[test]
    fn official_batch_honest_passes_forged_and_relabelled_rejected() {
        let registry = official_grid_registry(200);
        // Honest: 100 exact, 100 wrong (content error 1).
        let mut honest = String::new();
        for i in 0..200 {
            if i < 100 {
                honest.push_str(&official_row(&format!("t-{i}"), "AB\nCD", 1.0, 0.0, 0.0));
            } else {
                honest.push_str(&official_row(&format!("t-{i}"), "XX\nXX", 0.0, 1.0, 0.0));
            }
            honest.push('\n');
        }
        let (entry, stats) = entry_from_official_batch("m", "", &honest, &registry, 0.5).unwrap();
        assert_eq!(
            stats,
            OfficialBatchStats {
                expected: 200,
                scored: 200,
                provider_errors: 0,
                strict: 100
            }
        );
        assert_eq!(entry.overall.n, 200);
        assert_eq!(entry.overall.strict, 100);
        assert_eq!(entry.scored_ids.len(), 200);

        // Before (row-only, provenance required): a fully
        // forged 200/200 batch is accepted — the red result.
        let mut forged_rows = String::new();
        for i in 0..200 {
            forged_rows.push_str(&format!(
                "{{\"id\":\"t-{i}\",\"family\":\"symmetry\",\"verdict\":1,\"content_error_rate\":0,\"unique\":true,\"certificate_method\":\"propagation\",\"checker_id\":\"engine-uniqueness-v1\",\"answer_domain\":\"grid-rows\",\"equivalence\":\"exact-ideal\"}}\n"
            ));
        }
        let before = entry_from_jsonl_with_provenance("m", "", &forged_rows, true).unwrap();
        println!(
            "forged leaderboard: row-only accepted {}/200 strict; official must reject",
            before.overall.strict
        );
        assert_eq!(before.overall.strict, 200);
        // After: same claims with wrong replies re-score to 0.
        let mut forged = String::new();
        for i in 0..200 {
            forged.push_str(&official_row(&format!("t-{i}"), "XX\nXX", 1.0, 0.0, 0.0));
            forged.push('\n');
        }
        assert!(entry_from_official_batch("m", "", &forged, &registry, 0.5).is_err());
        // Forged without reply at all: missing reply refuses.
        assert!(entry_from_official_batch("m", "", &forged_rows, &registry, 0.5).is_err());

        // Relabelled failures: 1 honest pass + 199 provider
        // errors with plausible 503 text and usage evidence.
        // Row-only reads this as 100% on n=1; the attrition
        // lock refuses official admission.
        let mut relabelled = official_row("t-0", "AB\nCD", 1.0, 0.0, 0.0);
        relabelled.push('\n');
        for i in 1..200 {
            relabelled.push_str(&format!(
                "{{\"id\":\"t-{i}\",\"family\":\"symmetry\",\"error\":\"503 service unavailable\",\"finish_reason\":\"provider_error\",\"usage_present\":false}}\n"
            ));
        }
        let before = entry_from_jsonl_with_provenance("m", "", &relabelled, true).unwrap();
        println!(
            "relabelled failures: row-only strict {}/{} provider_errors {}; official must reject",
            before.overall.strict, before.overall.n, before.provider_errors
        );
        assert_eq!((before.overall.strict, before.overall.n), (1, 1));
        let err = entry_from_official_batch("m", "", &relabelled, &registry, 0.5).unwrap_err();
        assert!(err.contains("attrition lock"), "{err}");
        // Relabel with non-provider error text: refused on
        // classification even under the attrition bound.
        let small = official_grid_registry(4);
        let mut bad_text = String::new();
        for i in 0..3 {
            bad_text.push_str(&official_row(&format!("t-{i}"), "AB\nCD", 1.0, 0.0, 0.0));
            bad_text.push('\n');
        }
        bad_text.push_str(
            "{\"id\":\"t-3\",\"family\":\"symmetry\",\"error\":\"model answered wrongly\",\"usage_present\":false}\n",
        );
        assert!(entry_from_official_batch("m", "", &bad_text, &small, 0.5).is_err());
        // Relabel carrying the failed reply: refused.
        let with_reply = bad_text.replace(
            "\"error\":\"model answered wrongly\"",
            "\"error\":\"503\",\"reply\":\"XX\\\\nXX\"",
        );
        assert!(entry_from_official_batch("m", "", &with_reply, &small, 0.5).is_err());
        // Provider error without usage evidence: refused.
        let no_usage = bad_text.replace(
            "\"error\":\"model answered wrongly\",\"usage_present\":false",
            "\"error\":\"503 service unavailable\"",
        );
        assert!(entry_from_official_batch("m", "", &no_usage, &small, 0.5).is_err());
        // Genuine provider error under the bound: admitted
        // as no-data, denominator stated.
        let genuine = bad_text.replace(
            "\"error\":\"model answered wrongly\"",
            "\"error\":\"503 service unavailable\"",
        );
        let (entry, stats) = entry_from_official_batch("m", "", &genuine, &small, 0.5).unwrap();
        assert_eq!(
            (stats.scored, stats.provider_errors, stats.strict),
            (3, 1, 3)
        );
        assert_eq!(entry.provider_errors, 1);
        assert_eq!(entry.scored_ids.len(), 3);

        // Diagnostic headline=false rows: row-only accepts,
        // official refuses.
        let diagnostic = honest.replace(
            "\"equivalence\":\"exact-ideal\"}",
            "\"equivalence\":\"exact-ideal\",\"headline\":false}",
        );
        assert!(entry_from_jsonl_with_provenance("m", "", &diagnostic, true).is_ok());
        assert!(entry_from_official_batch("m", "", &diagnostic, &registry, 0.5).is_err());
        // Selective omission / extra / duplicate refuse.
        let omitted: String = honest.lines().take(199).collect::<Vec<_>>().join("\n");
        assert!(entry_from_official_batch("m", "", &omitted, &registry, 0.5).is_err());
        let extra = format!(
            "{honest}{}\n",
            official_row("t-999", "AB\nCD", 1.0, 0.0, 0.0)
        );
        assert!(entry_from_official_batch("m", "", &extra, &registry, 0.5).is_err());
        let dup = format!("{honest}{}\n", official_row("t-0", "AB\nCD", 1.0, 0.0, 0.0));
        assert!(entry_from_official_batch("m", "", &dup, &registry, 0.5).is_err());
        // Provenance spoof refuses.
        let spoof = honest.replacen(
            "\"certificate_method\":\"propagation\"",
            "\"certificate_method\":\"exhaustive\"",
            1,
        );
        assert!(entry_from_official_batch("m", "", &spoof, &registry, 0.5).is_err());
    }
}
