//! Error-pattern attack design and open-ended ceiling escalation.
//!
//! Mohamed's design (2026-12-19): a model scoring 100% on a
//! finite test has NOT had its ceiling measured -- it may solve
//! harder tasks. So difficulty escalation is open-ended: passing
//! every probe only raises a *lower bound* on the ceiling and
//! the engine keeps escalating (exponentially while the model
//! keeps passing, then binary-searching the bracket) until a
//! failure brackets the ceiling or the declared budget ends.
//! "100%" is reported as `ceiling_above_tested`, never as a
//! located ceiling.
//!
//! The attack half observes *which* errors a model makes, not
//! just how many. Every scored reply is classified into an
//! error pattern key (track x family x axis x error kind).
//! Patterns are collected with exact counts; a pattern is
//! *systematic* only with repeated evidence. For each systematic
//! pattern the engine designs targeted probes of the SAME task
//! type/idea in three directions:
//!
//! * `confirm_pattern`: same pattern, eased and hardened, fresh
//!   seeds -- is the flaw real and where is its boundary?
//! * `away_from_pattern`: same family/idea but a *different*
//!   difficulty axis than the implicated one -- does the model
//!   fall into a different pattern when the known flaw is removed?
//! * `escalate_strength`: axes with no systematic error are
//!   hardened open-endedly to find new patterns / the ceiling.
//!
//! Two models measured on the SAME task ids can be compared
//! pattern by pattern: shared weaknesses, exclusive weaknesses,
//! and discordant tasks (one passes, the other fails) are exact
//! counts, so weakness comparison is more precise than comparing
//! two aggregate scores. Comparing different task sets is a loud
//! error unless the caller explicitly asks for the intersection,
//! which is then reported with its size.
//!
//! Separation of concerns (unchanged ruler): attack probes are
//! diagnostic/adversarial, never headline. Discovery (targeted
//! probes chosen because the model failed) is biased selection
//! and is labelled as such; confirmation uses fresh seeds.
//! Every probe still goes through the ordinary certified
//! generation path -- this module only *plans* probes
//! (family/axis/level/seed); it never emits an uncertified task
//! and never changes the verdict rule (strict = exact proven
//! ideal, unique-ideal admission gate upstream).
//!
//! Mirrored in `lean/ErrorPatternAttack.lean`: finite 100% does
//! not locate a ceiling (refuted with a countermodel), the
//! escalation ladder is unbounded, targeted probe seeds are
//! pairwise distinct, pattern counts partition the observations,
//! two-model discordance is symmetric, and equal aggregate
//! scores do not imply equal error patterns (refuted).

use crate::adaptive::Track;
use crate::diagnostic::Axis;
use engine_core::{json_f64_prec, json_opt_f64_prec, json_str};
use std::collections::{BTreeMap, BTreeSet};

/// What kind of error a scored reply exhibited. `None` is a
/// strict pass. The taxonomy is deliberately about the *reply*,
/// not about hidden cognition: content vs form vs specific
/// systematic slips the scorer can name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ErrorKind {
    /// Strict pass: exact proven ideal.
    None,
    /// Content wrong, form clean (reasoning/execution of rules).
    Content,
    /// Content perfect, form wrong (format discipline only).
    Form,
    /// Both content and form wrong.
    ContentAndForm,
    /// Empty reply.
    Empty,
    /// Refusal / false impossibility claim.
    Refusal,
    /// Symbol/colour permutation collapse.
    Permutation,
    /// Colour-law slip with correct shape/positions.
    ColourLaw,
    /// Position/layout slip with correct symbols/colours.
    Position,
    /// Chain/sequence rule not followed (e.g. donor letter).
    ChainRule,
    /// Encoding right, decoded answer wrong (or vice versa is
    /// `Form`); understanding failure inside a correct wrapper.
    Encoding,
    /// Provider/transport failure: NOT a model error. Excluded
    /// from pattern rates, counted separately, never a zero.
    Provider,
}

impl ErrorKind {
    /// Parse a kind name.
    pub fn parse(name: &str) -> Result<ErrorKind, String> {
        Ok(match name {
            "none" | "pass" => ErrorKind::None,
            "content" => ErrorKind::Content,
            "form" => ErrorKind::Form,
            "content_form" | "content+form" => ErrorKind::ContentAndForm,
            "empty" => ErrorKind::Empty,
            "refusal" => ErrorKind::Refusal,
            "permutation" => ErrorKind::Permutation,
            "colour" | "color" | "colour_law" => ErrorKind::ColourLaw,
            "position" => ErrorKind::Position,
            "chain" | "chain_rule" => ErrorKind::ChainRule,
            "encoding" => ErrorKind::Encoding,
            "provider" => ErrorKind::Provider,
            other => return Err(format!("unknown error kind {other:?}")),
        })
    }
    /// Canonical name.
    pub fn name(self) -> &'static str {
        match self {
            ErrorKind::None => "none",
            ErrorKind::Content => "content",
            ErrorKind::Form => "form",
            ErrorKind::ContentAndForm => "content_form",
            ErrorKind::Empty => "empty",
            ErrorKind::Refusal => "refusal",
            ErrorKind::Permutation => "permutation",
            ErrorKind::ColourLaw => "colour_law",
            ErrorKind::Position => "position",
            ErrorKind::ChainRule => "chain_rule",
            ErrorKind::Encoding => "encoding",
            ErrorKind::Provider => "provider",
        }
    }
    /// Is this a model error (provider failures are not)?
    pub fn is_model_error(self) -> bool {
        !matches!(self, ErrorKind::None | ErrorKind::Provider)
    }
}

/** Task modality. Error-pattern laws are modality-general: the
same axis x error-kind signature observed systematically in two
or more modalities (text, programming, 3D scene, Blender, ...)
is a general observable error-pattern law candidate, not a surface
quirk of one format. */
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Modality {
    /// Text / symbol grid.
    Text,
    /// Programming / code task.
    Programming,
    /// Image task.
    Image,
    /// 3D scene task.
    Scene3d,
    /// Blender / design-program task.
    Blender,
    /// Audio task.
    Audio,
    /// Video task.
    Video,
    /// Interactive task.
    Interactive,
}

impl Modality {
    /// Parse a modality name.
    pub fn parse(name: &str) -> Result<Modality, String> {
        Ok(match name {
            "text" => Modality::Text,
            "programming" | "code" => Modality::Programming,
            "image" => Modality::Image,
            "3d" | "scene3d" | "scene_3d" => Modality::Scene3d,
            "blender" => Modality::Blender,
            "audio" => Modality::Audio,
            "video" => Modality::Video,
            "interactive" => Modality::Interactive,
            other => return Err(format!("unknown modality {other:?}")),
        })
    }
    /// Canonical name.
    pub fn name(self) -> &'static str {
        match self {
            Modality::Text => "text",
            Modality::Programming => "programming",
            Modality::Image => "image",
            Modality::Scene3d => "3d",
            Modality::Blender => "blender",
            Modality::Audio => "audio",
            Modality::Video => "video",
            Modality::Interactive => "interactive",
        }
    }
}

/// One scored reply, rich enough for pattern mining.
#[derive(Clone, Debug)]
pub struct PatternObservation {
    /// Stable task id (same id = same task/seed across models).
    pub task_id: String,
    /// Track.
    pub track: Track,
    /// Modality (text/programming/3D/Blender/...).
    pub modality: Modality,
    /// Task family/idea (e.g. `symmetry`, `relational`, `noise`).
    pub family: String,
    /// Difficulty axis the task stresses.
    pub axis: Axis,
    /// Open-ended difficulty level (not capped at the old ladder).
    pub level: u64,
    /// Seed the task was generated from (engine-private in live
    /// runs; recorded here only for probe planning distinctness).
    pub seed: u64,
    /// Strict pass.
    pub passed: bool,
    /// Classified error kind (`None` iff passed).
    pub kind: ErrorKind,
    /// Content error rate 0..=1 if recorded.
    pub content_error: Option<f64>,
    /// Form error rate 0..=1 if recorded.
    pub form_error: Option<f64>,
}

/// Pattern key: track x family x axis x error kind.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PatternKey {
    /// Modality.
    pub modality: Modality,
    /// Track name.
    pub track: String,
    /// Family/idea.
    pub family: String,
    /// Axis.
    pub axis: Axis,
    /// Error kind.
    pub kind: ErrorKind,
}

impl PatternKey {
    /// Stable `track/family/axis/kind` label.
    pub fn label(&self) -> String {
        format!(
            "{}/{}/{}/{}/{}",
            self.modality.name(),
            self.track,
            self.family,
            self.axis.name(),
            self.kind.name()
        )
    }
}

/// Collected statistics for one error pattern.
#[derive(Clone, Debug)]
pub struct PatternStat {
    /// Pattern key.
    pub key: PatternKey,
    /// Tasks in this (track,family,axis) cell, provider rows
    /// excluded.
    pub cell_trials: usize,
    /// Occurrences of this error kind in the cell.
    pub occurrences: usize,
    /// Occurrence rate within the cell.
    pub rate: f64,
    /// Mean content error over occurrences, if recorded.
    pub mean_content_error: Option<f64>,
    /// Lowest / highest level at which the pattern occurred.
    pub min_level: u64,
    /// Highest level at which the pattern occurred.
    pub max_level: u64,
    /// Systematic: repeated evidence, not a single slip.
    pub systematic: bool,
}

/// Minimum occurrences before a pattern may be called systematic.
pub const SYSTEMATIC_MIN_OCCURRENCES: usize = 3;
/// Minimum within-cell rate for systematic.
pub const SYSTEMATIC_MIN_RATE: f64 = 0.34;

/// Collect error patterns from observations. Provider rows are
/// excluded from every rate (counted by the caller separately);
/// passes define the cell denominator but are not a pattern.
/// Output sorted systematic-first, then rate, then occurrences,
/// so the flaws to attack surface at the top. Counts partition
/// the model-error observations exactly (Lean-mirrored).
pub fn collect_patterns(observations: &[PatternObservation]) -> Vec<PatternStat> {
    let mut cells: BTreeMap<(Modality, String, String, Axis), usize> = BTreeMap::new();
    let mut groups: BTreeMap<PatternKey, Vec<&PatternObservation>> = BTreeMap::new();
    for o in observations {
        if o.kind == ErrorKind::Provider {
            continue;
        }
        *cells
            .entry((
                o.modality,
                o.track.name().to_string(),
                o.family.clone(),
                o.axis,
            ))
            .or_default() += 1;
        if o.kind.is_model_error() {
            groups
                .entry(PatternKey {
                    modality: o.modality,
                    track: o.track.name().to_string(),
                    family: o.family.clone(),
                    axis: o.axis,
                    kind: o.kind,
                })
                .or_default()
                .push(o);
        }
    }
    let mut out: Vec<PatternStat> = groups
        .into_iter()
        .map(|(key, rows)| {
            let cell_trials = cells
                .get(&(
                    key.modality,
                    key.track.clone(),
                    key.family.clone(),
                    key.axis,
                ))
                .copied()
                .unwrap_or(rows.len());
            let occurrences = rows.len();
            let rate = occurrences as f64 / cell_trials.max(1) as f64;
            let vals: Vec<f64> = rows.iter().filter_map(|r| r.content_error).collect();
            PatternStat {
                systematic: occurrences >= SYSTEMATIC_MIN_OCCURRENCES
                    && rate >= SYSTEMATIC_MIN_RATE,
                mean_content_error: (!vals.is_empty())
                    .then_some(vals.iter().sum::<f64>() / vals.len() as f64),
                min_level: rows.iter().map(|r| r.level).min().unwrap_or(0),
                max_level: rows.iter().map(|r| r.level).max().unwrap_or(0),
                key,
                cell_trials,
                occurrences,
                rate,
            }
        })
        .collect();
    out.sort_by(|a, b| {
        b.systematic
            .cmp(&a.systematic)
            .then_with(|| {
                b.rate
                    .partial_cmp(&a.rate)
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .then_with(|| b.occurrences.cmp(&a.occurrences))
            .then_with(|| a.key.label().cmp(&b.key.label()))
    });
    out
}

/// Open-ended difficulty parameters for any level. Unlike the
/// finite 21-level ladder, at least four axes grow without bound
/// (size, rule count, nesting depth, length scale), so for any
/// proposed ceiling there is a harder certified task family
/// member -- 100% can always be escalated past. Saturating axes
/// (coupling class, languages) are named as saturating; the
/// unbounded axes carry the escalation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EscalationParams {
    /// Open-ended level.
    pub level: u64,
    /// Grid size (unbounded, odd).
    pub size: u64,
    /// Dynamic rule count (unbounded).
    pub rule_count: u64,
    /// Nesting depth (unbounded).
    pub nesting_depth: u64,
    /// Composition/question length scale (unbounded).
    pub length_scale: u64,
    /// Coupling class 0..=4 (saturating, named).
    pub coupling: u64,
    /// Deviations/exceptions (unbounded).
    pub deviations: u64,
    /// Noise dose percent 0..=90 (saturating at 90, named).
    pub noise_dose_pct: u64,
}

/// Monotone open-ended level -> parameters. Every field is
/// non-decreasing in level; size/rule_count/nesting/length/
/// deviations strictly increase eventually without bound.
pub fn escalation_params(level: u64) -> EscalationParams {
    EscalationParams {
        level,
        // Saturating throughout (fuzz 2026-12-23): level=u64::MAX
        // panicked on level*3 and would also overflow the plain
        // additions after saturating_mul; every field saturates.
        size: 5u64.saturating_add(level.saturating_mul(2)),
        rule_count: 4u64.saturating_add(level.saturating_mul(3)),
        nesting_depth: 1u64.saturating_add(level / 4),
        length_scale: 1u64.saturating_add(level),
        coupling: (level / 5).min(4),
        deviations: level / 2,
        noise_dose_pct: level.saturating_mul(3).min(90),
    }
}

/// Escalation inputs must not overflow the exponential level
/// climb downstream: the highest level a replay can reach is
/// bounded by start + 2^(passes+1); refuse inputs whose bound
/// leaves the safe range, loudly. (Fuzz 2026-12-23: start =
/// u64::MAX panicked the CLI and killed the UI handler thread.
/// One shared guard here replaces the duplicated CLI/UI copies.)
pub fn escalation_input_guard(start: u64, budget: usize, outcomes: &str) -> Result<(), String> {
    if budget > 100_000 {
        return Err(format!(
            "escalate: --budget {budget} exceeds the 100000 limit"
        ));
    }
    if outcomes.len() > 100_000 {
        return Err("escalate: --outcomes exceeds the 100000 limit".into());
    }
    let passes = outcomes.bytes().filter(|b| *b == b'1').count() as u32;
    if passes > 40 {
        return Err(
            "escalate: more than 40 passes would overflow the exponential level climb".into(),
        );
    }
    let climb = 1u64.checked_shl(passes + 1).unwrap_or(u64::MAX);
    match start.checked_add(climb) {
        Some(top) if top <= u64::MAX / 3 => Ok(()),
        _ => Err(format!(
            "escalate: --start {start} with {passes} passes overflows the level arithmetic"
        )),
    }
}

impl EscalationParams {
    /// JSON form.
    pub fn to_json(&self) -> String {
        format!(
            "{{\"level\":{},\"size\":{},\"rule_count\":{},\"nesting_depth\":{},\"length_scale\":{},\"coupling\":{},\"deviations\":{},\"noise_dose_pct\":{}}}",
            self.level,
            self.size,
            self.rule_count,
            self.nesting_depth,
            self.length_scale,
            self.coupling,
            self.deviations,
            self.noise_dose_pct
        )
    }
}

/// Why an escalation/attack run stopped (or has not).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EscalationStop {
    /// Still probing.
    Running,
    /// Adjacent pass/fail bracket: ceiling located exactly.
    CeilingLocated,
    /// Passed everything probed: ceiling is ABOVE the tested
    /// range. This is the 100% case -- a lower bound only,
    /// explicitly not a located ceiling.
    CeilingAboveTested,
    /// Failed the lowest probe: ceiling below the start level.
    BelowStart,
    /// Budget exhausted with residual uncertainty.
    BudgetExhausted,
}

impl EscalationStop {
    /// Stable name.
    pub fn name(self) -> &'static str {
        match self {
            EscalationStop::Running => "running",
            EscalationStop::CeilingLocated => "ceiling_located",
            EscalationStop::CeilingAboveTested => "ceiling_above_tested",
            EscalationStop::BelowStart => "below_start",
            EscalationStop::BudgetExhausted => "budget_exhausted",
        }
    }
}

/// Open-ended ceiling escalation controller.
///
/// Phase 1 (model keeps passing, incl. 100%): probe levels grow
/// exponentially (`start, start+1, start+3, start+7, ...` gaps
/// doubling), so a strong model's ceiling is bracketed in
/// O(log ceiling) probes instead of crawling one level at a
/// time, and there is no ladder top to hit.
/// Phase 2 (first failure): binary-search the pass/fail bracket
/// until adjacent -- the exact ceiling under the deterministic
/// threshold model; with a probabilistic model the bracket is
/// reported with counts, never as certainty.
#[derive(Clone, Debug)]
pub struct EscalationState {
    /// First level probed.
    pub start_level: u64,
    /// Highest level with a strict pass.
    pub confirmed_pass: Option<u64>,
    /// Lowest level with a strict fail.
    pub confirmed_fail: Option<u64>,
    /// Trials consumed.
    pub trials: usize,
    /// Trial budget.
    pub budget: usize,
    /// Current exponential gap while still passing.
    gap: u64,
    /// Next exponential probe while still passing.
    next_exponential: u64,
}

impl EscalationState {
    /// New escalation from `start_level` with a trial budget.
    pub fn new(start_level: u64, budget: usize) -> Result<EscalationState, String> {
        if budget == 0 {
            return Err("escalation budget must be >= 1".into());
        }
        Ok(EscalationState {
            start_level,
            confirmed_pass: None,
            confirmed_fail: None,
            trials: 0,
            budget,
            gap: 1,
            next_exponential: start_level,
        })
    }

    /// Stop reason. Passing everything within budget is
    /// `CeilingAboveTested` (100% case), never `CeilingLocated`.
    pub fn stop_reason(&self) -> EscalationStop {
        if let (Some(p), Some(f)) = (self.confirmed_pass, self.confirmed_fail) {
            if f == p + 1 {
                return EscalationStop::CeilingLocated;
            }
        }
        if self.confirmed_fail == Some(self.start_level) && self.confirmed_pass.is_none() {
            return EscalationStop::BelowStart;
        }
        if self.trials >= self.budget {
            if self.confirmed_fail.is_none() && self.confirmed_pass.is_some() {
                return EscalationStop::CeilingAboveTested;
            }
            return EscalationStop::BudgetExhausted;
        }
        EscalationStop::Running
    }

    /// Residual bracket width (levels strictly between bounds);
    /// `None` while no failure has bracketed the ceiling --
    /// uncertainty is open-ended above, stated honestly.
    pub fn uncertainty_width(&self) -> Option<u64> {
        match (self.confirmed_pass, self.confirmed_fail) {
            (Some(p), Some(f)) => Some(f.saturating_sub(p + 1)),
            (None, Some(f)) => Some(f.saturating_sub(self.start_level)),
            _ => None,
        }
    }

    /// Next level to probe, or `None` when stopped.
    pub fn next_level(&self) -> Option<u64> {
        if self.stop_reason() != EscalationStop::Running {
            return None;
        }
        match (self.confirmed_pass, self.confirmed_fail) {
            // Bracketed: binary search.
            (Some(p), Some(f)) => Some(p + (f - p) / 2),
            (None, Some(f)) => Some(self.start_level + (f - self.start_level) / 2),
            // Still passing (or nothing yet): exponential climb,
            // no top. This is what measures past 100%.
            _ => Some(self.next_exponential),
        }
    }

    /// Record a strict outcome at `level`.
    pub fn record(&mut self, level: u64, passed: bool) -> Result<(), String> {
        if self.stop_reason() != EscalationStop::Running {
            return Err(format!(
                "escalation already stopped ({})",
                self.stop_reason().name()
            ));
        }
        self.trials += 1;
        if passed {
            self.confirmed_pass = Some(self.confirmed_pass.map_or(level, |p| p.max(level)));
            if self.confirmed_fail.is_none() && level >= self.next_exponential {
                // Exponential climb: gaps 1,2,4,8,... from start.
                self.next_exponential = level.saturating_add(self.gap);
                self.gap = self.gap.saturating_mul(2);
            }
        } else {
            self.confirmed_fail = Some(self.confirmed_fail.map_or(level, |f| f.min(level)));
        }
        Ok(())
    }

    /// Replay outcomes (`1` pass / `0` fail) at the controller's
    /// probe levels; returns the probed level sequence.
    pub fn replay(&mut self, outcomes: &str) -> Result<Vec<u64>, String> {
        let mut probed = Vec::new();
        for ch in outcomes.chars() {
            let passed = match ch {
                '1' => true,
                '0' => false,
                other => return Err(format!("outcome {other:?} must be '1' or '0'")),
            };
            let Some(level) = self.next_level() else {
                break;
            };
            probed.push(level);
            self.record(level, passed)?;
        }
        Ok(probed)
    }

    /// JSON report. `ceiling_is_lower_bound_only` is true exactly
    /// in the 100% case.
    pub fn to_json(&self) -> String {
        let opt = |v: Option<u64>| v.map(|n| n.to_string()).unwrap_or_else(|| "null".into());
        let stop = self.stop_reason();
        let next = self
            .next_level()
            .map(|l| escalation_params(l).to_json())
            .unwrap_or_else(|| "null".into());
        format!(
            "{{\"kind\":\"ceiling_escalation\",\"diagnostic_only\":true,\"headline_ruler_changed\":false,\"start_level\":{},\"trials\":{},\"budget\":{},\"confirmed_pass\":{},\"confirmed_fail\":{},\"ceiling_lower_bound\":{},\"ceiling_is_lower_bound_only\":{},\"uncertainty_width\":{},\"stop_reason\":{},\"next_probe\":{}}}",
            self.start_level,
            self.trials,
            self.budget,
            opt(self.confirmed_pass),
            opt(self.confirmed_fail),
            opt(self.confirmed_pass),
            stop == EscalationStop::CeilingAboveTested,
            opt(self.uncertainty_width()),
            json_str(stop.name()),
            next
        )
    }
}

/// Why a targeted probe is being designed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeIntent {
    /// Same pattern eased: confirm the flaw is a ceiling.
    ConfirmEased,
    /// Same pattern hardened: locate the flaw boundary.
    ConfirmHardened,
    /// Same family/idea, different axis: remove the known flaw
    /// and see whether a different pattern appears.
    AwayFromPattern,
    /// No systematic error here: escalate to find the ceiling /
    /// new patterns.
    EscalateStrength,
}

impl ProbeIntent {
    /// Stable name.
    pub fn name(self) -> &'static str {
        match self {
            ProbeIntent::ConfirmEased => "confirm_eased",
            ProbeIntent::ConfirmHardened => "confirm_hardened",
            ProbeIntent::AwayFromPattern => "away_from_pattern",
            ProbeIntent::EscalateStrength => "escalate_strength",
        }
    }
}

/// One planned targeted probe. A plan, not a task: generation
/// still goes through certified generation with this
/// family/axis/level/seed, unique-ideal gate included.
#[derive(Clone, Debug)]
pub struct TargetedProbe {
    /// Intent.
    pub intent: ProbeIntent,
    /// Track.
    pub track: String,
    /// Family/idea (same type as the pattern's tasks).
    pub family: String,
    /// Axis stressed (differs from the pattern axis for
    /// `AwayFromPattern`).
    pub axis: Axis,
    /// Difficulty level.
    pub level: u64,
    /// Fresh seed, distinct from every observed seed and every
    /// other planned probe seed.
    pub seed: u64,
    /// Pattern label this probe targets (or `strength`).
    pub targets_pattern: String,
}

/// All difficulty axes, for away-from-pattern rotation.
pub const ALL_AXES: [Axis; 9] = [
    Axis::Size,
    Axis::Coupling,
    Axis::Permutation,
    Axis::Content,
    Axis::Dose,
    Axis::Density,
    Axis::Language,
    Axis::Deviations,
    Axis::Form,
];

/// Design targeted probes from collected patterns.
///
/// For each systematic pattern: one eased confirm (below the
/// lowest failing level), one hardened confirm (above the
/// highest failing level), and `away_per_pattern` probes of the
/// same family on rotating *other* axes at the pattern's level
/// range -- same idea, known flaw removed, hunting for other
/// patterns. If no systematic pattern exists (e.g. 100%), the
/// plan is pure strength escalation at exponentially rising
/// levels: the ceiling has not been measured yet.
///
/// Seeds are fresh: deterministic offsets above every observed
/// seed, pairwise distinct (Lean-mirrored). `seed_base` lets the
/// caller namespace a run; planned seeds never collide with
/// observed seeds at or below the observed maximum.
pub fn design_targeted_probes(
    observations: &[PatternObservation],
    patterns: &[PatternStat],
    away_per_pattern: usize,
    seed_base: u64,
) -> Vec<TargetedProbe> {
    let observed_max = observations.iter().map(|o| o.seed).max().unwrap_or(0);
    let mut next_seed = observed_max.max(seed_base).saturating_add(1);
    let mut fresh = move || {
        let s = next_seed;
        next_seed = next_seed.saturating_add(1);
        s
    };
    let systematic: Vec<&PatternStat> = patterns.iter().filter(|p| p.systematic).collect();
    let mut probes = Vec::new();
    if systematic.is_empty() {
        // 100% / no systematic flaw: escalate strengths. Anchor
        // on the hardest observed cell per family, climb
        // exponentially past it.
        let mut hardest: BTreeMap<(String, String), (Axis, u64)> = BTreeMap::new();
        for o in observations
            .iter()
            .filter(|o| o.kind != ErrorKind::Provider)
        {
            let e = hardest
                .entry((o.track.name().to_string(), o.family.clone()))
                .or_insert((o.axis, o.level));
            if o.level > e.1 {
                *e = (o.axis, o.level);
            }
        }
        for ((track, family), (axis, level)) in hardest {
            let mut gap = 1u64;
            for _ in 0..3 {
                let lvl = level.saturating_add(gap);
                probes.push(TargetedProbe {
                    intent: ProbeIntent::EscalateStrength,
                    track: track.clone(),
                    family: family.clone(),
                    axis,
                    level: lvl,
                    seed: fresh(),
                    targets_pattern: "strength".into(),
                });
                gap = gap.saturating_mul(2);
            }
        }
        return probes;
    }
    for p in systematic {
        let label = p.key.label();
        probes.push(TargetedProbe {
            intent: ProbeIntent::ConfirmEased,
            track: p.key.track.clone(),
            family: p.key.family.clone(),
            axis: p.key.axis,
            level: p.min_level.saturating_sub(2),
            seed: fresh(),
            targets_pattern: label.clone(),
        });
        probes.push(TargetedProbe {
            intent: ProbeIntent::ConfirmHardened,
            track: p.key.track.clone(),
            family: p.key.family.clone(),
            axis: p.key.axis,
            level: p.max_level.saturating_add(2),
            seed: fresh(),
            targets_pattern: label.clone(),
        });
        let others: Vec<Axis> = ALL_AXES.into_iter().filter(|a| *a != p.key.axis).collect();
        for i in 0..away_per_pattern {
            probes.push(TargetedProbe {
                intent: ProbeIntent::AwayFromPattern,
                track: p.key.track.clone(),
                family: p.key.family.clone(),
                axis: others[i % others.len()],
                level: p.max_level,
                seed: fresh(),
                targets_pattern: label.clone(),
            });
        }
    }
    probes
}

/// Two-model error-pattern comparison on the same tasks.
#[derive(Clone, Debug)]
pub struct ModelComparison {
    /// Tasks compared (identical id sets, or the explicit
    /// intersection size).
    pub compared_tasks: usize,
    /// Strict passes, model A / B.
    pub passes_a: usize,
    /// Strict passes, model B.
    pub passes_b: usize,
    /// Both pass / both fail / A only / B only (discordant).
    pub both_pass: usize,
    /// Both fail.
    pub both_fail: usize,
    /// A passes, B fails.
    pub a_only: usize,
    /// B passes, A fails.
    pub b_only: usize,
    /// Systematic pattern labels shared by both models.
    pub shared_weaknesses: Vec<String>,
    /// Systematic only in A.
    pub exclusive_a: Vec<String>,
    /// Systematic only in B.
    pub exclusive_b: Vec<String>,
    /// Per-pattern (label, rate_a, rate_b) for every pattern
    /// seen in either model, sorted by absolute rate gap desc.
    pub pattern_rates: Vec<(String, f64, f64)>,
}

/// Compare two models' error patterns.
///
/// Fairness contract: by default both observation sets must
/// cover exactly the same task ids (provider rows excluded);
/// otherwise this is a loud error naming the mismatch -- unequal
/// denominators are never silently merged. With
/// `allow_intersection`, only shared ids are compared and
/// `compared_tasks` states the intersection size.
pub fn compare_models(
    a: &[PatternObservation],
    b: &[PatternObservation],
    allow_intersection: bool,
) -> Result<ModelComparison, String> {
    fn map(rows: &[PatternObservation]) -> BTreeMap<String, &PatternObservation> {
        rows.iter()
            .filter(|o| o.kind != ErrorKind::Provider)
            .map(|o| (o.task_id.clone(), o))
            .collect()
    }
    let (ma, mb) = (map(a), map(b));
    let ids_a: BTreeSet<&String> = ma.keys().collect();
    let ids_b: BTreeSet<&String> = mb.keys().collect();
    if ids_a != ids_b && !allow_intersection {
        return Err(format!(
            "task sets differ ({} vs {} ids, {} shared); pass allow_intersection to compare the shared subset explicitly",
            ids_a.len(),
            ids_b.len(),
            ids_a.intersection(&ids_b).count()
        ));
    }
    let shared: Vec<&String> = ids_a.intersection(&ids_b).copied().collect();
    if shared.is_empty() {
        return Err("no shared task ids to compare".into());
    }
    let (mut both_pass, mut both_fail, mut a_only, mut b_only) = (0, 0, 0, 0);
    let rows_a: Vec<PatternObservation> = shared.iter().map(|id| ma[*id].clone()).collect();
    let rows_b: Vec<PatternObservation> = shared.iter().map(|id| mb[*id].clone()).collect();
    for id in &shared {
        match (ma[*id].passed, mb[*id].passed) {
            (true, true) => both_pass += 1,
            (false, false) => both_fail += 1,
            (true, false) => a_only += 1,
            (false, true) => b_only += 1,
        }
    }
    let pa = collect_patterns(&rows_a);
    let pb = collect_patterns(&rows_b);
    let sys = |ps: &[PatternStat]| -> BTreeSet<String> {
        ps.iter()
            .filter(|p| p.systematic)
            .map(|p| p.key.label())
            .collect()
    };
    let (sa, sb) = (sys(&pa), sys(&pb));
    let rates = |ps: &[PatternStat]| -> BTreeMap<String, f64> {
        ps.iter().map(|p| (p.key.label(), p.rate)).collect()
    };
    let (ra, rb) = (rates(&pa), rates(&pb));
    let labels: BTreeSet<&String> = ra.keys().chain(rb.keys()).collect();
    let mut pattern_rates: Vec<(String, f64, f64)> = labels
        .into_iter()
        .map(|l| {
            (
                l.clone(),
                ra.get(l).copied().unwrap_or(0.0),
                rb.get(l).copied().unwrap_or(0.0),
            )
        })
        .collect();
    pattern_rates.sort_by(|x, y| {
        (y.1 - y.2)
            .abs()
            .partial_cmp(&(x.1 - x.2).abs())
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| x.0.cmp(&y.0))
    });
    Ok(ModelComparison {
        compared_tasks: shared.len(),
        passes_a: rows_a.iter().filter(|o| o.passed).count(),
        passes_b: rows_b.iter().filter(|o| o.passed).count(),
        both_pass,
        both_fail,
        a_only,
        b_only,
        shared_weaknesses: sa.intersection(&sb).cloned().collect(),
        exclusive_a: sa.difference(&sb).cloned().collect(),
        exclusive_b: sb.difference(&sa).cloned().collect(),
        pattern_rates,
    })
}

/// Parse compact pattern observations:
/// `task_id:track:family:axis:level:seed:outcome:kind` comma
/// separated; outcome `1`/`0`. Loud on malformed input.
pub fn parse_pattern_observations(text: &str) -> Result<Vec<PatternObservation>, String> {
    let mut out = Vec::new();
    for part in text.split(',').filter(|s| !s.trim().is_empty()) {
        let f: Vec<&str> = part.trim().split(':').collect();
        if f.len() != 8 && f.len() != 9 {
            return Err(format!(
                "observation {part:?} must be task_id:track:family:axis:level:seed:outcome:kind"
            ));
        }
        let passed = match f[6] {
            "1" => true,
            "0" => false,
            other => return Err(format!("outcome {other:?} must be 1 or 0")),
        };
        let kind = ErrorKind::parse(f[7])?;
        if passed && kind.is_model_error() {
            return Err(format!(
                "passed observation {part:?} cannot carry an error kind"
            ));
        }
        out.push(PatternObservation {
            task_id: f[0].to_string(),
            track: Track::parse(f[1])?,
            modality: if f.len() == 9 {
                Modality::parse(f[8])?
            } else {
                Modality::Text
            },
            family: f[2].to_string(),
            axis: Axis::parse(f[3])?,
            level: f[4].parse().map_err(|_| format!("bad level in {part:?}"))?,
            seed: f[5].parse().map_err(|_| format!("bad seed in {part:?}"))?,
            passed,
            kind: if passed { ErrorKind::None } else { kind },
            content_error: None,
            form_error: None,
        });
    }
    if out.is_empty() {
        return Err("no observations".into());
    }
    Ok(out)
}

fn patterns_json(patterns: &[PatternStat]) -> String {
    let entries: Vec<String> = patterns
        .iter()
        .map(|p| {
            format!(
                "{{\"pattern\":{},\"cell_trials\":{},\"occurrences\":{},\"rate\":{},\"mean_content_error\":{},\"min_level\":{},\"max_level\":{},\"systematic\":{}}}",
                json_str(&p.key.label()),
                p.cell_trials,
                p.occurrences,
                json_f64_prec(p.rate, 4),
                json_opt_f64_prec(p.mean_content_error, 4),
                p.min_level,
                p.max_level,
                p.systematic
            )
        })
        .collect();
    format!("[{}]", entries.join(","))
}

fn probes_json(probes: &[TargetedProbe]) -> String {
    let entries: Vec<String> = probes
        .iter()
        .map(|p| {
            format!(
                "{{\"intent\":{},\"track\":{},\"family\":{},\"axis\":{},\"level\":{},\"seed\":{},\"targets_pattern\":{},\"params\":{}}}",
                json_str(p.intent.name()),
                json_str(&p.track),
                json_str(&p.family),
                json_str(p.axis.name()),
                p.level,
                p.seed,
                json_str(&p.targets_pattern),
                escalation_params(p.level).to_json()
            )
        })
        .collect();
    format!("[{}]", entries.join(","))
}

/// Full attack-design report for one model: collected patterns +
/// targeted probe plan. Diagnostic/adversarial only; discovery
/// selection bias is named in the report itself.
pub fn attack_report_json(observations: &[PatternObservation], away_per_pattern: usize) -> String {
    let patterns = collect_patterns(observations);
    let probes = design_targeted_probes(observations, &patterns, away_per_pattern, 0);
    let provider = observations
        .iter()
        .filter(|o| o.kind == ErrorKind::Provider)
        .count();
    let valid = observations.len() - provider;
    let passes = observations.iter().filter(|o| o.passed).count();
    format!(
        "{{\"kind\":\"error_pattern_attack\",\"diagnostic_only\":true,\"headline_ruler_changed\":false,\"selection_bias\":\"targeted probes are discovery, chosen because the model failed; confirm on fresh seeds, never headline\",\"valid_tasks\":{},\"passes\":{},\"provider_errors\":{},\"perfect_score\":{},\"ceiling_measured\":false,\"patterns\":{},\"targeted_probes\":{}}}",
        valid,
        passes,
        provider,
        valid > 0 && passes == valid,
        patterns_json(&patterns),
        probes_json(&probes)
    )
}

/// Two-model comparison report JSON.
pub fn comparison_json(cmp: &ModelComparison) -> String {
    let list = |v: &[String]| {
        format!(
            "[{}]",
            v.iter().map(|s| json_str(s)).collect::<Vec<_>>().join(",")
        )
    };
    let rates: Vec<String> = cmp
        .pattern_rates
        .iter()
        .map(|(l, ra, rb)| {
            format!(
                "{{\"pattern\":{},\"rate_a\":{},\"rate_b\":{},\"gap\":{}}}",
                json_str(l),
                json_f64_prec(*ra, 4),
                json_f64_prec(*rb, 4),
                json_f64_prec((ra - rb).abs(), 4)
            )
        })
        .collect();
    format!(
        "{{\"kind\":\"two_model_error_patterns\",\"diagnostic_only\":true,\"headline_ruler_changed\":false,\"compared_tasks\":{},\"passes_a\":{},\"passes_b\":{},\"both_pass\":{},\"both_fail\":{},\"a_only\":{},\"b_only\":{},\"shared_weaknesses\":{},\"exclusive_a\":{},\"exclusive_b\":{},\"pattern_rates\":[{}]}}",
        cmp.compared_tasks,
        cmp.passes_a,
        cmp.passes_b,
        cmp.both_pass,
        cmp.both_fail,
        cmp.a_only,
        cmp.b_only,
        list(&cmp.shared_weaknesses),
        list(&cmp.exclusive_a),
        list(&cmp.exclusive_b),
        rates.join(",")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obs(
        id: &str,
        family: &str,
        axis: Axis,
        level: u64,
        seed: u64,
        passed: bool,
        kind: ErrorKind,
    ) -> PatternObservation {
        PatternObservation {
            task_id: id.into(),
            track: Track::Spatial,
            modality: Modality::Text,
            family: family.into(),
            axis,
            level,
            seed,
            passed,
            kind: if passed { ErrorKind::None } else { kind },
            content_error: Some(if passed { 0.0 } else { 0.5 }),
            form_error: Some(0.0),
        }
    }

    #[test]
    fn perfect_score_escalates_past_100_percent() {
        // 100% within budget: ceiling above tested, lower bound
        // only, exponential climb with no ladder top.
        let mut s = EscalationState::new(10, 6).unwrap();
        let probed = s.replay("111111").unwrap();
        assert_eq!(probed, vec![10, 11, 13, 17, 25, 41]);
        assert_eq!(s.stop_reason(), EscalationStop::CeilingAboveTested);
        assert_eq!(s.confirmed_pass, Some(41));
        assert_eq!(s.uncertainty_width(), None);
        let json = s.to_json();
        assert!(json.contains("\"ceiling_is_lower_bound_only\":true"));
        assert!(json.contains("\"ceiling_above_tested\""));
    }

    #[test]
    fn escalation_brackets_then_locates_ceiling() {
        // True ceiling 30: exponential climb brackets it, binary
        // search locates it exactly, few probes.
        let mut s = EscalationState::new(0, 64).unwrap();
        while let Some(level) = s.next_level() {
            s.record(level, level <= 30).unwrap();
        }
        assert_eq!(s.stop_reason(), EscalationStop::CeilingLocated);
        assert_eq!(s.confirmed_pass, Some(30));
        assert_eq!(s.confirmed_fail, Some(31));
        assert!(s.trials <= 12, "trials {}", s.trials);
        // Huge ceiling also bracketed logarithmically.
        let mut s = EscalationState::new(0, 64).unwrap();
        while let Some(level) = s.next_level() {
            s.record(level, level <= 1_000_000).unwrap();
        }
        assert_eq!(s.confirmed_pass, Some(1_000_000));
        assert!(s.trials <= 42, "trials {}", s.trials);
    }

    #[test]
    fn escalation_params_unbounded_and_monotone() {
        for level in [0u64, 1, 20, 21, 100, 10_000] {
            let (a, b) = (escalation_params(level), escalation_params(level + 1));
            assert!(b.size >= a.size && b.rule_count >= a.rule_count);
            assert!(b.nesting_depth >= a.nesting_depth);
            assert!(b.length_scale > a.length_scale);
            assert!(b.deviations >= a.deviations);
        }
        // Past the old 21-level ladder everything keeps growing.
        assert!(escalation_params(10_000).size > escalation_params(20).size);
        assert!(escalation_params(10_000).rule_count > 30_000);
        // Fuzz 2026-12-23 root fix: level=u64::MAX panicked on
        // level*3 (and the plain additions); all fields saturate.
        let top = escalation_params(u64::MAX);
        assert_eq!(top.noise_dose_pct, 90);
        assert_eq!(top.size, u64::MAX);
        assert_eq!(top.rule_count, u64::MAX);
        assert_eq!(top.length_scale, u64::MAX);
        assert_eq!(top.coupling, 4);
        // Shared input guard (deduplicated from CLI/UI copies):
        // extreme start/budget/passes are loud errors, ordinary
        // inputs pass unchanged.
        assert!(escalation_input_guard(0, 32, "111").is_ok());
        assert!(escalation_input_guard(u64::MAX, 32, "111").is_err());
        assert!(escalation_input_guard(0, 100_001, "").is_err());
        assert!(escalation_input_guard(0, 32, &"1".repeat(41)).is_err());
    }

    #[test]
    fn patterns_collected_systematic_vs_slip() {
        let mut rows = Vec::new();
        // Permutation collapse: 4/5 in its cell -> systematic.
        for i in 0..4 {
            rows.push(obs(
                &format!("p{i}"),
                "symmetry",
                Axis::Permutation,
                12 + i,
                100 + i,
                false,
                ErrorKind::Permutation,
            ));
        }
        rows.push(obs(
            "p4",
            "symmetry",
            Axis::Permutation,
            12,
            104,
            true,
            ErrorKind::None,
        ));
        // One form slip -> not systematic.
        rows.push(obs(
            "f0",
            "tiling",
            Axis::Form,
            8,
            200,
            false,
            ErrorKind::Form,
        ));
        rows.push(obs(
            "f1",
            "tiling",
            Axis::Form,
            8,
            201,
            true,
            ErrorKind::None,
        ));
        // Provider row excluded from rates.
        rows.push(obs(
            "x0",
            "tiling",
            Axis::Form,
            8,
            202,
            false,
            ErrorKind::Provider,
        ));
        let patterns = collect_patterns(&rows);
        assert_eq!(patterns.len(), 2);
        assert!(patterns[0].systematic);
        assert_eq!(patterns[0].occurrences, 4);
        assert_eq!(patterns[0].cell_trials, 5);
        assert!(!patterns[1].systematic);
        // Counts partition model-error observations.
        let total: usize = patterns.iter().map(|p| p.occurrences).sum();
        assert_eq!(total, 5);
    }

    #[test]
    fn targeted_probes_same_family_away_axis_fresh_seeds() {
        let mut rows = Vec::new();
        for i in 0..4u64 {
            rows.push(obs(
                &format!("p{i}"),
                "symmetry",
                Axis::Permutation,
                12 + i,
                100 + i,
                false,
                ErrorKind::Permutation,
            ));
        }
        let patterns = collect_patterns(&rows);
        let probes = design_targeted_probes(&rows, &patterns, 3, 0);
        // confirm eased + hardened + 3 away.
        assert_eq!(probes.len(), 5);
        assert!(probes.iter().all(|p| p.family == "symmetry"));
        let away: Vec<_> = probes
            .iter()
            .filter(|p| p.intent == ProbeIntent::AwayFromPattern)
            .collect();
        assert_eq!(away.len(), 3);
        assert!(away.iter().all(|p| p.axis != Axis::Permutation));
        // Seeds fresh and pairwise distinct.
        let seeds: BTreeSet<u64> = probes.iter().map(|p| p.seed).collect();
        assert_eq!(seeds.len(), probes.len());
        assert!(seeds.iter().all(|s| *s > 103));
        let eased = &probes[0];
        assert_eq!(eased.intent, ProbeIntent::ConfirmEased);
        assert_eq!(eased.level, 10);
        assert_eq!(probes[1].level, 17);
    }

    #[test]
    fn perfect_model_gets_strength_escalation_plan() {
        let rows = vec![
            obs("a", "symmetry", Axis::Size, 20, 1, true, ErrorKind::None),
            obs("b", "tiling", Axis::Coupling, 18, 2, true, ErrorKind::None),
        ];
        let patterns = collect_patterns(&rows);
        assert!(patterns.is_empty());
        let probes = design_targeted_probes(&rows, &patterns, 3, 0);
        assert_eq!(probes.len(), 6);
        assert!(probes
            .iter()
            .all(|p| p.intent == ProbeIntent::EscalateStrength));
        let sym: Vec<u64> = probes
            .iter()
            .filter(|p| p.family == "symmetry")
            .map(|p| p.level)
            .collect();
        assert_eq!(sym, vec![21, 22, 24]);
        let json = attack_report_json(&rows, 3);
        assert!(json.contains("\"perfect_score\":true"));
        assert!(json.contains("\"ceiling_measured\":false"));
    }

    #[test]
    fn two_model_comparison_exact_and_fair() {
        // Same 6 tasks. A: permutation weakness. B: form weakness.
        // Equal aggregate passes, different patterns.
        let mk = |kind: ErrorKind| -> Vec<PatternObservation> {
            (0..6u64)
                .map(|i| {
                    let passed = i >= 3;
                    obs(
                        &format!("t{i}"),
                        "symmetry",
                        Axis::Permutation,
                        12,
                        100 + i,
                        passed,
                        kind,
                    )
                })
                .collect()
        };
        let a = mk(ErrorKind::Permutation);
        let b = mk(ErrorKind::Form);
        let cmp = compare_models(&a, &b, false).unwrap();
        assert_eq!(cmp.compared_tasks, 6);
        assert_eq!(cmp.passes_a, cmp.passes_b);
        assert_eq!((cmp.both_pass, cmp.both_fail), (3, 3));
        assert_eq!((cmp.a_only, cmp.b_only), (0, 0));
        assert!(cmp.shared_weaknesses.is_empty());
        assert_eq!(cmp.exclusive_a.len(), 1);
        assert_eq!(cmp.exclusive_b.len(), 1);
        assert_ne!(cmp.exclusive_a, cmp.exclusive_b);
        // Discordance: flip one B outcome.
        let mut b2 = b.clone();
        b2[0].passed = true;
        b2[0].kind = ErrorKind::None;
        let cmp2 = compare_models(&a, &b2, false).unwrap();
        assert_eq!((cmp2.a_only, cmp2.b_only), (0, 1));
        // Different task sets: loud error, intersection explicit.
        let mut b3 = b.clone();
        b3[0].task_id = "other".into();
        assert!(compare_models(&a, &b3, false).is_err());
        let cmp3 = compare_models(&a, &b3, true).unwrap();
        assert_eq!(cmp3.compared_tasks, 5);
    }

    #[test]
    fn parse_compact_observations_loud() {
        let rows = parse_pattern_observations(
            "t1:spatial:symmetry:permutation:12:100:0:permutation,t2:spatial:symmetry:size:20:101:1:none",
        )
        .unwrap();
        assert_eq!(rows.len(), 2);
        assert!(!rows[0].passed && rows[1].passed);
        assert!(parse_pattern_observations("t1:spatial:symmetry:size:1:1:1:content").is_err());
        assert!(parse_pattern_observations("bogus").is_err());
        assert!(parse_pattern_observations("").is_err());
    }
}

/// One attack round: a batch of tasks at one difficulty level.
/// The attack escalates round by round until a round scores 0%.
#[derive(Clone, Copy, Debug)]
pub struct AttackRound {
    /// Round index, 1-based.
    pub round: usize,
    /// Difficulty level of this round (open-ended).
    pub level: u64,
    /// Valid tasks in the round (provider rows excluded).
    pub tasks: usize,
    /// Strict passes in the round.
    pub passes: usize,
}

impl AttackRound {
    /// Strict pass rate of the round, 0..=1.
    pub fn rate(&self) -> f64 {
        if self.tasks == 0 {
            0.0
        } else {
            self.passes as f64 / self.tasks as f64
        }
    }
}

/// Attack score: how high the model climbed before a 0% round.
///
/// Mohamed's rule: escalate until the model scores 0% in a round;
/// the higher the rounds it survives, the higher its score. The
/// primary score is the highest level with at least one strict
/// pass; the tiebreak is the area under the round-rate curve.
/// If the budget ends before any 0% round, the score is a lower
/// bound only (`zero_reached: false`) — the model was not broken
/// within budget, exactly like the 100% ceiling case.
#[derive(Clone, Debug)]
pub struct AttackScore {
    /// Rounds with at least one pass.
    pub rounds_survived: usize,
    /// Highest level with at least one pass (primary score).
    pub highest_level_with_pass: Option<u64>,
    /// Round index of the first confirmed 0% round, if reached.
    pub zero_round: Option<usize>,
    /// Level of the confirmed 0% round, if reached.
    pub zero_level: Option<u64>,
    /// Area under the round-rate curve (tiebreak).
    pub area: f64,
    /// True iff a confirmed 0% round stopped the attack.
    pub zero_reached: bool,
}

/// Minimum valid tasks for a 0% round to count as confirmed
/// (a 0/1 round is noise, not a break).
pub const ZERO_ROUND_MIN_TASKS: usize = 5;

/// Score an attack run from its rounds, in order. Rounds after
/// the first confirmed 0% round are ignored for the score (the
/// attack should have stopped there) and that is stated by
/// `zero_round` being the first such round.
pub fn attack_score(rounds: &[AttackRound]) -> AttackScore {
    let mut survived = 0usize;
    let mut highest: Option<u64> = None;
    let mut area = 0.0f64;
    let mut zero_round = None;
    let mut zero_level = None;
    for r in rounds {
        if zero_round.is_some() {
            break;
        }
        area += r.rate();
        if r.passes > 0 {
            survived += 1;
            highest = Some(highest.map_or(r.level, |h| h.max(r.level)));
        } else if r.tasks >= ZERO_ROUND_MIN_TASKS {
            zero_round = Some(r.round);
            zero_level = Some(r.level);
        }
    }
    AttackScore {
        rounds_survived: survived,
        highest_level_with_pass: highest,
        zero_round,
        zero_level,
        area,
        zero_reached: zero_round.is_some(),
    }
}

/// Next attack round level given the rounds so far, or `None`
/// when a confirmed 0% round already stopped the attack.
/// 100% round -> exponential jump; partial round -> small step
/// (near the break point, measure finely); unconfirmed 0%
/// (too few tasks) -> same level with a bigger batch, signalled
/// by returning the same level.
pub fn next_attack_level(rounds: &[AttackRound], start_level: u64) -> Option<u64> {
    let score = attack_score(rounds);
    if score.zero_reached {
        return None;
    }
    let Some(last) = rounds.last() else {
        return Some(start_level);
    };
    if last.passes == 0 {
        // Unconfirmed zero: re-probe same level, larger batch.
        return Some(last.level);
    }
    if last.rate() >= 0.999 {
        // Perfect round: jump exponentially by round count.
        let gap = 1u64
            .checked_shl((last.round - 1).min(20) as u32)
            .unwrap_or(1 << 20);
        Some(last.level.saturating_add(gap))
    } else if last.rate() >= 0.5 {
        Some(last.level.saturating_add(2))
    } else {
        Some(last.level.saturating_add(1))
    }
}

/// Adversary plan for the next attack round: mine the error
/// patterns observed so far and design the next round's probes
/// (confirm + away-from-pattern + strength escalation) at the
/// next attack level. This is the weakness-pattern adversary:
/// each round is designed from the model's own failures, same
/// task ideas, fresh seeds, certified generation downstream.
pub fn adversary_next_round(
    observations: &[PatternObservation],
    rounds: &[AttackRound],
    start_level: u64,
    away_per_pattern: usize,
) -> Option<(u64, Vec<TargetedProbe>)> {
    // Routed through the bayes_select kill gate with no
    // evidence: selector disabled, fixed-offset order kept.
    // Passing evidence may only reorder this diagnostic plan
    // (see `adversary_next_round_bayes`).
    let plan =
        adversary_next_round_bayes(observations, rounds, start_level, away_per_pattern, None)?;
    Some((plan.level, plan.probes))
}

/// Diagnostic attack plan with the bayes_select ordering gate
/// applied. `selector_enabled` is true only when kill-gate
/// evidence passed every clause; otherwise `probes` keep the
/// fixed-offset design order exactly and `kill_reasons` says
/// why. Always diagnostic-only: this plan never selects
/// headline tasks and never locked-confirmation tasks (the
/// selector entry point rejects those purposes in code).
#[derive(Clone, Debug)]
pub struct BayesAttackPlan {
    /// Next attack level.
    pub level: u64,
    /// Planned probes (bayes-ordered iff selector enabled).
    pub probes: Vec<TargetedProbe>,
    /// Always true.
    pub diagnostic_only: bool,
    /// Always false.
    pub headline_ruler_changed: bool,
    /// Whether bayes ordering was actually applied.
    pub selector_enabled: bool,
    /// `fixed_default` / `optional_experimental` /
    /// `kill_gate_enabled` (bayes_select::DiagnosticMode).
    pub selector_mode: String,
    /// True only for opt-in experimental ordering while kill
    /// evidence is failing: results are diagnostic discovery,
    /// never headline, and kill reasons stay reported.
    pub experimental: bool,
    /// Failed kill clauses (empty iff enabled).
    pub kill_reasons: Vec<String>,
    /// Logged selection probability of the ordering policy
    /// (1.0 for deterministic argmax ordering; logged always
    /// so adaptive-selection bias stays correctable).
    pub selection_probability: f64,
    /// Hypothesis labels the posterior was over.
    pub hypotheses: Vec<String>,
    /// Posterior probabilities after replaying observations
    /// (declared templates, NOT calibrated probabilities).
    pub posterior_probabilities: Vec<f64>,
}

/// Adversary plan routed through the bayes_select kill gate.
///
/// Hypotheses: no-weakness, form-execution, content-planning,
/// one `Weakness(label)` per systematic pattern (capped so the
/// total stays within the selector limit), mandatory Unknown.
/// The posterior replays non-provider observations (provider
/// rows are never an outcome); candidates are the fixed-offset
/// targeted probes themselves, so enabling the selector can
/// only REORDER the diagnostic plan -- it cannot invent tasks,
/// change seeds, touch the headline ruler, or choose
/// locked-confirmation seeds. Confirmation of any located
/// weakness remains prespecified fresh seeds via `pcas_lc`.
///
/// Measured 2026-12-21 evidence fails the kill gate (see
/// `research/bayes-select-wiring-20261221.md`), so with no
/// passing evidence this returns the fixed-offset order.
pub fn adversary_next_round_bayes(
    observations: &[PatternObservation],
    rounds: &[AttackRound],
    start_level: u64,
    away_per_pattern: usize,
    evidence: Option<&crate::bayes_select::KillGateEvidence>,
) -> Option<BayesAttackPlan> {
    adversary_next_round_bayes_mode(
        observations,
        rounds,
        start_level,
        away_per_pattern,
        evidence,
        false,
    )
}

/// Optional experimental diagnostic attack plan (Mohamed's
/// rule: experimental, never mandatory). With `opt_in` the
/// intent-aware model-averaged selector may REORDER the same
/// fixed diagnostic probes even while kill-gate evidence is
/// failing; the plan is labelled experimental, kill reasons
/// stay reported, and headline / locked-confirmation selection
/// remains forbidden in code. Without opt-in this is exactly
/// the fixed-default plan. This is how fresh labelled attack
/// data to improve the selector is gathered honestly.
pub fn adversary_next_round_bayes_optional(
    observations: &[PatternObservation],
    rounds: &[AttackRound],
    start_level: u64,
    away_per_pattern: usize,
    evidence: Option<&crate::bayes_select::KillGateEvidence>,
    opt_in: bool,
) -> Option<BayesAttackPlan> {
    adversary_next_round_bayes_mode(
        observations,
        rounds,
        start_level,
        away_per_pattern,
        evidence,
        opt_in,
    )
}

fn adversary_next_round_bayes_mode(
    observations: &[PatternObservation],
    rounds: &[AttackRound],
    start_level: u64,
    away_per_pattern: usize,
    evidence: Option<&crate::bayes_select::KillGateEvidence>,
    opt_in: bool,
) -> Option<BayesAttackPlan> {
    use crate::bayes_select::{
        expand_strength_grid, marginal_probabilities, order_for_purpose, order_optional_diagnostic,
        template_likelihood_kind, Candidate, Constraints, DiagnosticMode, Hypothesis, Outcome,
        Posterior, ProbeKind, SelectionPurpose, STRENGTH_GRID,
    };
    let level = next_attack_level(rounds, start_level)?;
    let patterns = collect_patterns(observations);
    let mut probes = design_targeted_probes(observations, &patterns, away_per_pattern, 0);
    for p in &mut probes {
        if p.intent == ProbeIntent::EscalateStrength {
            p.level = level;
        }
    }
    let systematic_labels: Vec<String> = patterns
        .iter()
        .filter(|p| p.systematic)
        .map(|p| p.key.label())
        .take(crate::bayes_select::MAX_HYPOTHESES / STRENGTH_GRID.len() - 4)
        .collect();
    let mut hypotheses = vec![
        Hypothesis::NoWeakness,
        Hypothesis::FormExecution,
        Hypothesis::ContentPlanning,
    ];
    for label in &systematic_labels {
        hypotheses.push(Hypothesis::Weakness(label.clone()));
    }
    hypotheses.push(Hypothesis::Unknown);
    // Intent-aware model averaging: each base hypothesis is
    // paired with strength copies (0 / half / full declared
    // intent effect), so eased/hardened/away probes are scored
    // as what they are without betting on one effect size.
    let base_hypotheses = hypotheses.clone();
    let hypotheses = expand_strength_grid(&base_hypotheses, &STRENGTH_GRID);
    let prior = vec![1.0; hypotheses.len()];
    let mut posterior = Posterior::new(hypotheses.clone(), &prior).ok()?;
    for o in observations {
        if o.kind == ErrorKind::Provider {
            continue;
        }
        let label = PatternKey {
            modality: o.modality,
            track: o.track.name().to_string(),
            family: o.family.clone(),
            axis: o.axis,
            kind: o.kind,
        }
        .label();
        let matched = o.kind.is_model_error() && systematic_labels.contains(&label);
        let target = if matched { Some(label.as_str()) } else { None };
        let candidate = Candidate {
            id: 0,
            branch: o.track.name().to_string(),
            targets_pattern: target.map(|s| s.to_string()),
            likelihood: template_likelihood_kind(&hypotheses, target, ProbeKind::Matched),
            cost: 0.0,
            shortcut_risk: 0.0,
            seed: o.seed,
        };
        let outcome = Outcome::from_reply(
            o.passed,
            o.content_error.unwrap_or(if o.passed { 0.0 } else { 1.0 }),
            o.form_error.unwrap_or(0.0),
            matched,
        );
        // Template likelihoods are valid by construction; a
        // failure here would be a bug, and skipping the update
        // keeps the diagnostic plan available regardless.
        let _ = posterior.update(&candidate, outcome);
    }
    let candidates: Vec<Candidate> = probes
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let target = if p.intent == ProbeIntent::EscalateStrength {
                None
            } else {
                Some(p.targets_pattern.as_str())
            };
            let kind = match p.intent {
                ProbeIntent::ConfirmEased => ProbeKind::Eased,
                ProbeIntent::ConfirmHardened | ProbeIntent::EscalateStrength => ProbeKind::Hardened,
                ProbeIntent::AwayFromPattern => ProbeKind::Away,
            };
            Candidate {
                id: i as u64,
                branch: p.track.clone(),
                targets_pattern: target.map(|s| s.to_string()),
                likelihood: template_likelihood_kind(&hypotheses, target, kind),
                cost: 0.0,
                shortcut_risk: 0.0,
                seed: p.seed,
            }
        })
        .collect();
    let constraints = Constraints {
        deficit_branches: Vec::new(),
        used_seeds: observations.iter().map(|o| o.seed).collect(),
        lambda_cost: 0.0,
        mu_shortcut: 0.0,
    };
    let kill_reasons: Vec<String> = match evidence {
        Some(e) => e.evaluate().iter().map(|r| r.name().to_string()).collect(),
        None => vec!["no_evidence".to_string()],
    };
    let mut selector_enabled = false;
    let mut selector_mode = DiagnosticMode::FixedDefault;
    let order_result = if kill_reasons.is_empty() {
        selector_mode = DiagnosticMode::KillGateEnabled;
        order_for_purpose(
            &posterior,
            &candidates,
            &constraints,
            SelectionPurpose::DiagnosticDiscovery,
            evidence,
        )
    } else if opt_in {
        selector_mode = DiagnosticMode::OptionalExperimental;
        order_optional_diagnostic(
            &posterior,
            &candidates,
            &constraints,
            SelectionPurpose::DiagnosticDiscovery,
            true,
        )
    } else {
        Err(crate::bayes_select::SelectError::SelectorKilled)
    };
    if let Ok(order) = order_result {
        // Reorder only: same probes, same seeds, same plan
        // multiset. Probes excluded by feasibility (reused
        // seed) keep their relative order at the tail.
        let mut reordered: Vec<TargetedProbe> = order.iter().map(|&i| probes[i].clone()).collect();
        for (i, p) in probes.iter().enumerate() {
            if !order.contains(&i) {
                reordered.push(p.clone());
            }
        }
        probes = reordered;
        selector_enabled = true;
    }
    if !selector_enabled {
        selector_mode = DiagnosticMode::FixedDefault;
    }
    Some(BayesAttackPlan {
        level,
        probes,
        diagnostic_only: true,
        headline_ruler_changed: false,
        selector_enabled,
        selector_mode: selector_mode.name().to_string(),
        experimental: selector_mode == DiagnosticMode::OptionalExperimental,
        // Kill reasons stay reported in optional experimental
        // mode: the label must not hide failing evidence.
        kill_reasons: if selector_mode == DiagnosticMode::KillGateEnabled {
            Vec::new()
        } else {
            kill_reasons
        },
        selection_probability: 1.0,
        hypotheses: base_hypotheses.iter().map(|h| h.label()).collect(),
        posterior_probabilities: marginal_probabilities(
            &posterior,
            base_hypotheses.len(),
            STRENGTH_GRID.len(),
        ),
    })
}

/// Parse attack rounds: `level:tasks:passes` comma separated.
pub fn parse_attack_rounds(text: &str) -> Result<Vec<AttackRound>, String> {
    let mut out = Vec::new();
    for (i, part) in text.split(',').filter(|s| !s.trim().is_empty()).enumerate() {
        let f: Vec<&str> = part.trim().split(':').collect();
        if f.len() != 3 {
            return Err(format!("round {part:?} must be level:tasks:passes"));
        }
        let level: u64 = f[0].parse().map_err(|_| format!("bad level in {part:?}"))?;
        let tasks: usize = f[1].parse().map_err(|_| format!("bad tasks in {part:?}"))?;
        let passes: usize = f[2]
            .parse()
            .map_err(|_| format!("bad passes in {part:?}"))?;
        if passes > tasks {
            return Err(format!("passes exceed tasks in {part:?}"));
        }
        out.push(AttackRound {
            round: i + 1,
            level,
            tasks,
            passes,
        });
    }
    if out.is_empty() {
        return Err("no rounds".into());
    }
    Ok(out)
}

/// Attack-rounds report JSON: score, zero status, next level.
pub fn attack_rounds_json(rounds: &[AttackRound], start_level: u64) -> String {
    let s = attack_score(rounds);
    let opt = |v: Option<u64>| v.map(|n| n.to_string()).unwrap_or_else(|| "null".into());
    let entries: Vec<String> = rounds
        .iter()
        .map(|r| {
            format!(
                "{{\"round\":{},\"level\":{},\"tasks\":{},\"passes\":{},\"rate\":{}}}",
                r.round,
                r.level,
                r.tasks,
                r.passes,
                json_f64_prec(r.rate(), 4)
            )
        })
        .collect();
    format!(
        "{{\"kind\":\"attack_rounds\",\"diagnostic_only\":true,\"headline_ruler_changed\":false,\"rule\":\"escalate rounds until a confirmed 0% round; higher surviving rounds = higher score; no zero within budget = lower bound only\",\"rounds\":[{}],\"rounds_survived\":{},\"attack_score_level\":{},\"area\":{},\"zero_reached\":{},\"zero_round\":{},\"zero_level\":{},\"score_is_lower_bound_only\":{},\"next_level\":{}}}",
        entries.join(","),
        s.rounds_survived,
        opt(s.highest_level_with_pass),
        json_f64_prec(s.area, 4),
        s.zero_reached,
        s.zero_round.map(|n| n.to_string()).unwrap_or_else(|| "null".into()),
        opt(s.zero_level),
        !s.zero_reached,
        opt(next_attack_level(rounds, start_level))
    )
}

#[cfg(test)]
mod attack_round_tests {
    use super::*;

    fn rounds(spec: &[(u64, usize, usize)]) -> Vec<AttackRound> {
        spec.iter()
            .enumerate()
            .map(|(i, &(level, tasks, passes))| AttackRound {
                round: i + 1,
                level,
                tasks,
                passes,
            })
            .collect()
    }

    #[test]
    fn escalate_until_zero_higher_rounds_higher_score() {
        // Perfect, perfect, partial, then 0%: broken at level 25.
        let r = rounds(&[(10, 10, 10), (11, 10, 10), (13, 10, 4), (14, 10, 0)]);
        let s = attack_score(&r);
        assert!(s.zero_reached);
        assert_eq!(s.rounds_survived, 3);
        assert_eq!(s.highest_level_with_pass, Some(13));
        assert_eq!(s.zero_level, Some(14));
        assert_eq!(next_attack_level(&r, 10), None);
        // A model surviving to higher rounds scores higher.
        let stronger = rounds(&[(10, 10, 10), (20, 10, 10), (40, 10, 5), (42, 10, 0)]);
        assert!(attack_score(&stronger).highest_level_with_pass > s.highest_level_with_pass);
    }

    #[test]
    fn no_zero_within_budget_is_lower_bound_only() {
        let r = rounds(&[(10, 10, 10), (11, 10, 10)]);
        let s = attack_score(&r);
        assert!(!s.zero_reached);
        // Perfect rounds jump exponentially.
        assert_eq!(next_attack_level(&r, 10), Some(13));
        let json = attack_rounds_json(&r, 10);
        assert!(json.contains("\"score_is_lower_bound_only\":true"));
    }

    #[test]
    fn unconfirmed_zero_reprobes_same_level() {
        // 0/2 is noise, not a break: same level, bigger batch.
        let r = rounds(&[(10, 10, 10), (11, 2, 0)]);
        assert!(!attack_score(&r).zero_reached);
        assert_eq!(next_attack_level(&r, 10), Some(11));
        // Partial round steps finely.
        let r = rounds(&[(10, 10, 3)]);
        assert_eq!(next_attack_level(&r, 10), Some(11));
        assert!(parse_attack_rounds("10:5:6").is_err());
        assert_eq!(parse_attack_rounds("10:10:10,11:10:0").unwrap().len(), 2);
    }

    #[test]
    fn adversary_designs_next_round_from_patterns() {
        let mut rows = Vec::new();
        for i in 0..4u64 {
            rows.push(PatternObservation {
                task_id: format!("p{i}"),
                track: Track::Spatial,
                modality: Modality::Text,
                family: "symmetry".into(),
                axis: Axis::Permutation,
                level: 12 + i,
                seed: 100 + i,
                passed: false,
                kind: ErrorKind::Permutation,
                content_error: Some(0.9),
                form_error: Some(0.0),
            });
        }
        let r = rounds(&[(12, 10, 6)]);
        let (level, probes) = adversary_next_round(&rows, &r, 10, 3).unwrap();
        assert_eq!(level, 14);
        assert!(probes
            .iter()
            .any(|p| p.intent == ProbeIntent::AwayFromPattern));
        assert!(probes.iter().all(|p| p.family == "symmetry"));
    }

    #[test]
    fn bayes_plan_disabled_by_default_and_only_reorders_when_enabled() {
        use crate::bayes_select::KillGateEvidence;
        let mut rows = Vec::new();
        for i in 0..4u64 {
            rows.push(PatternObservation {
                task_id: format!("p{i}"),
                track: Track::Spatial,
                modality: Modality::Text,
                family: "symmetry".into(),
                axis: Axis::Permutation,
                level: 12 + i,
                seed: 100 + i,
                passed: false,
                kind: ErrorKind::Permutation,
                content_error: Some(0.9),
                form_error: Some(0.0),
            });
        }
        // Provider row must never become an outcome.
        rows.push(PatternObservation {
            task_id: "prov".into(),
            track: Track::Spatial,
            modality: Modality::Text,
            family: "symmetry".into(),
            axis: Axis::Permutation,
            level: 12,
            seed: 999,
            passed: false,
            kind: ErrorKind::Provider,
            content_error: None,
            form_error: None,
        });
        let r = rounds(&[(12, 10, 6)]);
        let (level, fixed) = adversary_next_round(&rows, &r, 10, 3).unwrap();
        // No evidence: disabled, identical fixed-offset order.
        let plan = adversary_next_round_bayes(&rows, &r, 10, 3, None).unwrap();
        assert_eq!(plan.level, level);
        assert!(!plan.selector_enabled);
        assert!(plan.diagnostic_only && !plan.headline_ruler_changed);
        assert_eq!(plan.kill_reasons, vec!["no_evidence".to_string()]);
        assert_eq!(
            plan.probes.iter().map(|p| p.seed).collect::<Vec<_>>(),
            fixed.iter().map(|p| p.seed).collect::<Vec<_>>()
        );
        assert!(plan.hypotheses.iter().any(|h| h == "unknown"));
        assert!((plan.posterior_probabilities.iter().sum::<f64>() - 1.0).abs() < 1e-9);
        // Measured 2026-12-21 evidence: killed, order unchanged.
        let measured = KillGateEvidence {
            sim_trials: 2000,
            sim_probe_reduction_pct: 10.21,
            sim_accuracy_gain_pp: 0.70,
            heldout_n: 54,
            heldout_logloss_gain: -0.566,
            unknown_mean_probability: 0.9903,
            unknown_prior_probability: 1.0 / 6.0,
            ablation_accuracy_gain_pp: 17.95,
            headline_contamination: false,
            selection_probability_logged: true,
            confirmation_selected_by_selector: false,
        };
        let plan = adversary_next_round_bayes(&rows, &r, 10, 3, Some(&measured)).unwrap();
        assert!(!plan.selector_enabled);
        assert!(plan
            .kill_reasons
            .contains(&"simulation_gain_too_small".to_string()));
        assert!(plan
            .kill_reasons
            .contains(&"heldout_logloss_not_better".to_string()));
        assert_eq!(
            plan.probes.iter().map(|p| p.seed).collect::<Vec<_>>(),
            fixed.iter().map(|p| p.seed).collect::<Vec<_>>()
        );
        // Passing evidence: enabled, but only a permutation of
        // the same diagnostic probes/seeds -- no new tasks, no
        // headline or confirmation selection.
        let passing = KillGateEvidence {
            sim_probe_reduction_pct: 20.0,
            heldout_logloss_gain: 0.05,
            ..measured
        };
        let plan = adversary_next_round_bayes(&rows, &r, 10, 3, Some(&passing)).unwrap();
        assert!(plan.selector_enabled);
        assert!(plan.kill_reasons.is_empty());
        assert_eq!(plan.selection_probability, 1.0);
        let mut got: Vec<u64> = plan.probes.iter().map(|p| p.seed).collect();
        let mut want: Vec<u64> = fixed.iter().map(|p| p.seed).collect();
        got.sort_unstable();
        want.sort_unstable();
        assert_eq!(got, want);
        assert_eq!(plan.selector_mode, "kill_gate_enabled");
        assert!(!plan.experimental);
        // Optional experimental (Mohamed: experimental, never
        // mandatory): without opt-in the fixed order stands;
        // with opt-in the same probes may be reordered, labelled
        // experimental, kill reasons still reported, headline
        // untouched.
        let plan =
            adversary_next_round_bayes_optional(&rows, &r, 10, 3, Some(&measured), false).unwrap();
        assert!(!plan.selector_enabled);
        assert_eq!(plan.selector_mode, "fixed_default");
        assert_eq!(
            plan.probes.iter().map(|p| p.seed).collect::<Vec<_>>(),
            fixed.iter().map(|p| p.seed).collect::<Vec<_>>()
        );
        let plan =
            adversary_next_round_bayes_optional(&rows, &r, 10, 3, Some(&measured), true).unwrap();
        assert!(plan.selector_enabled);
        assert!(plan.experimental);
        assert_eq!(plan.selector_mode, "optional_experimental");
        assert!(plan.diagnostic_only && !plan.headline_ruler_changed);
        assert!(plan
            .kill_reasons
            .contains(&"heldout_logloss_not_better".to_string()));
        let mut got: Vec<u64> = plan.probes.iter().map(|p| p.seed).collect();
        got.sort_unstable();
        assert_eq!(got, want);
        assert!((plan.posterior_probabilities.iter().sum::<f64>() - 1.0).abs() < 1e-9);
    }
}

/// Strength of one WEAKNESS (error) pattern in one model: rate
/// weighted by evidence volume, 0..=1. This is how strongly the
/// flaw manifests -- a high value is a worse weakness, never a
/// skill or capability strength. A pattern seen 3/3 times is
/// weaker evidence than 30/30 at the same rate; this says so.
pub fn weakness_pattern_strength(stat: &PatternStat) -> f64 {
    let evidence = (stat.occurrences.min(10) as f64) / 10.0;
    stat.rate * (0.5 + 0.5 * evidence)
}

/// A modality-general observable error-pattern law candidate:
/// the same axis x error-kind signature, systematic in >= 2
/// modalities. Example: permutation collapse in text AND
/// programming AND a 3D scene is one general observable flaw
/// signature, not three unrelated quirks. It describes replies,
/// not internal thinking or mechanism.
#[derive(Clone, Debug)]
pub struct PatternLaw {
    /// Axis of the signature.
    pub axis: Axis,
    /// Error kind of the signature.
    pub kind: ErrorKind,
    /// Modalities where it is systematic.
    pub modalities: Vec<Modality>,
    /// Mean weakness-pattern strength across those modalities
    /// (higher = flaw manifests more strongly, not a skill).
    pub mean_weakness_pattern_strength: f64,
    /// Total occurrences across modalities.
    pub occurrences: usize,
}

/// Collect modality-general laws from collected patterns.
pub fn collect_pattern_laws(patterns: &[PatternStat]) -> Vec<PatternLaw> {
    let mut groups: BTreeMap<(Axis, ErrorKind), Vec<&PatternStat>> = BTreeMap::new();
    for p in patterns.iter().filter(|p| p.systematic) {
        groups.entry((p.key.axis, p.key.kind)).or_default().push(p);
    }
    let mut laws: Vec<PatternLaw> = groups
        .into_iter()
        .filter_map(|((axis, kind), rows)| {
            let modalities: Vec<Modality> = {
                let set: BTreeSet<Modality> = rows.iter().map(|r| r.key.modality).collect();
                set.into_iter().collect()
            };
            if modalities.len() < 2 {
                return None;
            }
            Some(PatternLaw {
                axis,
                kind,
                mean_weakness_pattern_strength: rows
                    .iter()
                    .map(|r| weakness_pattern_strength(r))
                    .sum::<f64>()
                    / rows.len() as f64,
                occurrences: rows.iter().map(|r| r.occurrences).sum(),
                modalities,
            })
        })
        .collect();
    laws.sort_by(|a, b| {
        b.mean_weakness_pattern_strength
            .partial_cmp(&a.mean_weakness_pattern_strength)
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    laws
}

/// Magnitude-aware similarity of two error-pattern rate vectors
/// over the union of pattern keys (missing key = rate 0), as
/// Bray-Curtis similarity (quantitative Sorensen-Dice):
/// `2 * sum(min(x_i, y_i)) / sum(x_i + y_i)`, in 0..=1.
///
/// Why not cosine (the previous component)? Cosine is
/// magnitude-blind: it compares direction only. Refutation,
/// observed live (Muse vs DeepSeek, 15 shared tasks): rates
/// position 0.80 vs 0.0667 and form 0.20 vs 0.0 gave cosine
/// 0.9701 -- near-identical by cosine despite a 12x rate gap --
/// inflating the weighted percentage to 31.77 while outcome
/// agreement was 0.0667 and systematic Jaccard 0. Cosine is now
/// reported only as a labelled direction diagnostic and carries
/// no weight.
///
/// Why not `1 - mean|x_i - y_i|`? Refutation: disjoint patterns
/// at small rates (0.01 on key A vs 0.01 on key B) score 0.99,
/// i.e. near-identical despite sharing no error pattern at all.
/// Bray-Curtis is 0 there, at any magnitude.
///
/// Properties (each pinned by an adversarial test below):
/// identical vectors = 1; both error-free (empty/all-zero) = 1;
/// disjoint support = 0; one error-free, other any errors = 0;
/// same direction at 10x magnitude is far from 1
/// (0.08 vs 0.80 on one key = 0.182); the live case above =
/// 0.125. Symmetric; bounded 0..=1 for rates in 0..=1
/// (non-finite / out-of-range inputs are clamped to 0..=1).
///
/// Limit: rates are within-cell proportions and each pattern key
/// contributes its rate mass equally; keys backed by different
/// cell trial counts are not trial-weighted. The per-pattern
/// rates and gaps stay explicit in the report for that reason.
pub fn pattern_rate_similarity(pairs: &[(f64, f64)]) -> f64 {
    let clean = |v: f64| {
        if v.is_finite() {
            v.clamp(0.0, 1.0)
        } else {
            0.0
        }
    };
    let (mut min_sum, mut total) = (0.0f64, 0.0f64);
    for &(x, y) in pairs {
        let (x, y) = (clean(x), clean(y));
        min_sum += x.min(y);
        total += x + y;
    }
    if total == 0.0 {
        1.0 // both error-free: identical observable error profile
    } else {
        (2.0 * min_sum / total).clamp(0.0, 1.0)
    }
}

/// Observable error-pattern similarity between two models on the
/// same tasks, as exact components plus one weighted percentage.
/// This compares observable replies only (strict outcomes and
/// classified error patterns); it is NOT a measure of internal
/// thinking, reasoning process, or mechanism, and must not be
/// reported as one.
///
/// Components (each 0..=1, all reported, never hidden inside the
/// headline percentage):
/// * outcome agreement: same strict verdict per task;
/// * pattern-rate similarity: magnitude-aware Bray-Curtis over
///   the union of pattern keys (see `pattern_rate_similarity`;
///   1 if both error-free, 0 if disjoint);
/// * systematic Jaccard: shared systematic weaknesses over
///   their union (1 if neither has any).
///
/// The direction-only cosine is kept as a labelled diagnostic
/// with zero weight, because alone it is magnitude-blind (see
/// the refutation on `pattern_rate_similarity`).
///
/// `observable_error_pattern_similarity_pct =
/// 100*(0.4*agreement + 0.3*pattern_rate_similarity +
/// 0.3*jaccard)`. The weights are a declared reporting choice,
/// not a measured quantity; the components are the evidence.
#[derive(Clone, Debug)]
pub struct ObservableErrorPatternSimilarity {
    /// Outcome agreement 0..=1.
    pub outcome_agreement: f64,
    /// Magnitude-aware pattern-rate similarity 0..=1
    /// (Bray-Curtis; the weighted component).
    pub pattern_rate_similarity: f64,
    /// Direction-only pattern-rate cosine 0..=1. Diagnostic
    /// only, zero weight: magnitude-blind, so a high value with
    /// a low `pattern_rate_similarity` means "same kinds of
    /// errors at very different rates", not similar models.
    pub pattern_direction_cosine_diagnostic: f64,
    /// Systematic-weakness Jaccard 0..=1.
    pub systematic_jaccard: f64,
    /// Weighted observable error-pattern similarity 0..=100.
    pub observable_error_pattern_similarity_pct: f64,
    /// Pattern labels where rates differ most (label, a, b).
    pub biggest_differences: Vec<(String, f64, f64)>,
}

/// Backwards-compatible alias. The old name overclaimed internal
/// thinking; prefer `ObservableErrorPatternSimilarity`.
pub type ThinkingSimilarity = ObservableErrorPatternSimilarity;

/// Compute observable error-pattern similarity from a two-model
/// comparison plus the underlying observations (pattern vectors).
pub fn observable_error_pattern_similarity(
    cmp: &ModelComparison,
    a: &[PatternObservation],
    b: &[PatternObservation],
) -> ObservableErrorPatternSimilarity {
    let agreement = if cmp.compared_tasks == 0 {
        0.0
    } else {
        (cmp.both_pass + cmp.both_fail) as f64 / cmp.compared_tasks as f64
    };
    // Pattern vectors are restricted to the shared task ids
    // (provider rows excluded), matching `cmp`: under
    // allow_intersection, non-shared tasks must not leak into
    // the similarity through the rate vectors.
    let ids = |rows: &[PatternObservation]| -> BTreeSet<String> {
        rows.iter()
            .filter(|o| o.kind != ErrorKind::Provider)
            .map(|o| o.task_id.clone())
            .collect()
    };
    let (ia, ib) = (ids(a), ids(b));
    let shared: BTreeSet<&String> = ia.intersection(&ib).collect();
    let restrict = |rows: &[PatternObservation]| -> Vec<PatternObservation> {
        rows.iter()
            .filter(|o| shared.contains(&o.task_id))
            .cloned()
            .collect()
    };
    let pa = collect_patterns(&restrict(a));
    let pb = collect_patterns(&restrict(b));
    let va: BTreeMap<String, f64> = pa.iter().map(|p| (p.key.label(), p.rate)).collect();
    let vb: BTreeMap<String, f64> = pb.iter().map(|p| (p.key.label(), p.rate)).collect();
    let labels: BTreeSet<&String> = va.keys().chain(vb.keys()).collect();
    let pairs: Vec<(f64, f64)> = labels
        .iter()
        .map(|l| {
            (
                va.get(*l).copied().unwrap_or(0.0),
                vb.get(*l).copied().unwrap_or(0.0),
            )
        })
        .collect();
    let rate_similarity = pattern_rate_similarity(&pairs);
    let (mut dot, mut na, mut nb) = (0.0f64, 0.0f64, 0.0f64);
    for &(x, y) in &pairs {
        dot += x * y;
        na += x * x;
        nb += y * y;
    }
    let cosine = if na == 0.0 && nb == 0.0 {
        1.0
    } else if na == 0.0 || nb == 0.0 {
        0.0
    } else {
        (dot / (na.sqrt() * nb.sqrt())).clamp(0.0, 1.0)
    };
    let union = cmp.shared_weaknesses.len() + cmp.exclusive_a.len() + cmp.exclusive_b.len();
    let jaccard = if union == 0 {
        1.0
    } else {
        cmp.shared_weaknesses.len() as f64 / union as f64
    };
    ObservableErrorPatternSimilarity {
        outcome_agreement: agreement,
        pattern_rate_similarity: rate_similarity,
        pattern_direction_cosine_diagnostic: cosine,
        systematic_jaccard: jaccard,
        observable_error_pattern_similarity_pct: 100.0
            * (0.4 * agreement + 0.3 * rate_similarity + 0.3 * jaccard),
        biggest_differences: cmp.pattern_rates.iter().take(5).cloned().collect(),
    }
}

/// Backwards-compatible wrapper; the old name overclaimed
/// internal thinking. Prefer `observable_error_pattern_similarity`.
#[deprecated(note = "observable error patterns only; use observable_error_pattern_similarity")]
pub fn thinking_similarity(
    cmp: &ModelComparison,
    a: &[PatternObservation],
    b: &[PatternObservation],
) -> ObservableErrorPatternSimilarity {
    observable_error_pattern_similarity(cmp, a, b)
}

/// Precise per-model score bundle: not one number. Strict rate,
/// mean content/form error, systematic weakness patterns with
/// their weakness-pattern strengths, modality-general laws, and
/// (when rounds are supplied) the attack score. Every component
/// exact from rows.
#[derive(Clone, Debug)]
pub struct PreciseScore {
    /// Valid tasks (provider excluded).
    pub valid_tasks: usize,
    /// Strict passes.
    pub passes: usize,
    /// Strict rate 0..=1.
    pub strict_rate: f64,
    /// Mean content error if recorded.
    pub mean_content_error: Option<f64>,
    /// Mean form error if recorded.
    pub mean_form_error: Option<f64>,
    /// Systematic WEAKNESS patterns, strongest flaw first
    /// (label, weakness-pattern strength). High = the error
    /// pattern manifests strongly; never a skill strength.
    pub systematic_weakness_pattern_strengths: Vec<(String, f64)>,
    /// Modality-general laws.
    pub laws: Vec<PatternLaw>,
}

/// Compute the precise score bundle for one model.
pub fn precise_score(observations: &[PatternObservation]) -> PreciseScore {
    let valid: Vec<&PatternObservation> = observations
        .iter()
        .filter(|o| o.kind != ErrorKind::Provider)
        .collect();
    let passes = valid.iter().filter(|o| o.passed).count();
    let mean = |f: fn(&PatternObservation) -> Option<f64>| {
        let vals: Vec<f64> = valid.iter().filter_map(|o| f(o)).collect();
        (!vals.is_empty()).then_some(vals.iter().sum::<f64>() / vals.len() as f64)
    };
    let patterns = collect_patterns(observations);
    let mut weakness_strengths: Vec<(String, f64)> = patterns
        .iter()
        .filter(|p| p.systematic)
        .map(|p| (p.key.label(), weakness_pattern_strength(p)))
        .collect();
    weakness_strengths.sort_by(|x, y| y.1.partial_cmp(&x.1).unwrap_or(std::cmp::Ordering::Equal));
    PreciseScore {
        valid_tasks: valid.len(),
        passes,
        strict_rate: if valid.is_empty() {
            0.0
        } else {
            passes as f64 / valid.len() as f64
        },
        mean_content_error: mean(|o| o.content_error),
        mean_form_error: mean(|o| o.form_error),
        systematic_weakness_pattern_strengths: weakness_strengths,
        laws: collect_pattern_laws(&patterns),
    }
}

fn laws_json(laws: &[PatternLaw]) -> String {
    let entries: Vec<String> = laws
        .iter()
        .map(|l| {
            format!(
                "{{\"axis\":{},\"kind\":{},\"modalities\":[{}],\"mean_weakness_pattern_strength\":{},\"occurrences\":{}}}",
                json_str(l.axis.name()),
                json_str(l.kind.name()),
                l.modalities
                    .iter()
                    .map(|m| json_str(m.name()))
                    .collect::<Vec<_>>()
                    .join(","),
                json_f64_prec(l.mean_weakness_pattern_strength, 4),
                l.occurrences
            )
        })
        .collect();
    format!("[{}]", entries.join(","))
}

/// Full two-model report: comparison + observable error-pattern
/// similarity % + precise score bundle per model +
/// modality-general laws each. Not just a score, but how similar
/// the two models' OBSERVABLE error patterns are, where they
/// differ, and how strongly each weakness pattern manifests.
/// Nothing here measures internal thinking or mechanism.
///
/// JSON compatibility: `thinking_similarity_pct` is retained
/// ONLY as a deprecated alias of
/// `observable_error_pattern_similarity_pct` (same value) because
/// existing consumers in other files read it (manual_tests.rs
/// assertion, engine-cli ui.html label); those callers should
/// migrate to the observable name and drop the thinking label.
/// No alias is kept for the old `systematic_strengths`: no
/// consumer reads it, and the name invited reading an error
/// pattern's strength as a skill.
pub fn full_comparison_json(
    a: &[PatternObservation],
    b: &[PatternObservation],
    allow_intersection: bool,
) -> Result<String, String> {
    let cmp = compare_models(a, b, allow_intersection)?;
    let sim = observable_error_pattern_similarity(&cmp, a, b);
    let score = |s: &PreciseScore| {
        let weakness_strengths: Vec<String> = s
            .systematic_weakness_pattern_strengths
            .iter()
            .map(|(l, v)| {
                format!(
                    "{{\"pattern\":{},\"weakness_pattern_strength\":{}}}",
                    json_str(l),
                    json_f64_prec(*v, 4)
                )
            })
            .collect();
        format!(
            "{{\"valid_tasks\":{},\"passes\":{},\"strict_rate\":{},\"mean_content_error\":{},\"mean_form_error\":{},\"systematic_weakness_pattern_strengths\":[{}],\"general_laws\":{}}}",
            s.valid_tasks,
            s.passes,
            json_f64_prec(s.strict_rate, 4),
            json_opt_f64_prec(s.mean_content_error, 4),
            json_opt_f64_prec(s.mean_form_error, 4),
            weakness_strengths.join(","),
            laws_json(&s.laws)
        )
    };
    let diffs: Vec<String> = sim
        .biggest_differences
        .iter()
        .map(|(l, ra, rb)| {
            format!(
                "{{\"pattern\":{},\"rate_a\":{},\"rate_b\":{}}}",
                json_str(l),
                json_f64_prec(*ra, 4),
                json_f64_prec(*rb, 4)
            )
        })
        .collect();
    Ok(format!(
        "{{\"kind\":\"observable_error_pattern_comparison\",\"diagnostic_only\":true,\"headline_ruler_changed\":false,\"interpretation\":\"observable error patterns only; not internal thinking or mechanism\",\"comparison\":{},\"observable_error_pattern_similarity_pct\":{},\"thinking_similarity_pct\":{},\"thinking_similarity_pct_deprecated_alias_of\":\"observable_error_pattern_similarity_pct\",\"components\":{{\"outcome_agreement\":{},\"pattern_rate_similarity\":{},\"pattern_rate_similarity_method\":\"bray_curtis_2_sum_min_over_sum_rates\",\"pattern_direction_cosine_diagnostic_only\":{},\"systematic_jaccard\":{},\"weights\":\"0.4 agreement + 0.3 pattern_rate_similarity + 0.3 jaccard; cosine diagnostic only, zero weight\"}},\"biggest_differences\":[{}],\"model_a\":{},\"model_b\":{}}}",
        comparison_json(&cmp),
        json_f64_prec(sim.observable_error_pattern_similarity_pct, 2),
        json_f64_prec(sim.observable_error_pattern_similarity_pct, 2),
        json_f64_prec(sim.outcome_agreement, 4),
        json_f64_prec(sim.pattern_rate_similarity, 4),
        json_f64_prec(sim.pattern_direction_cosine_diagnostic, 4),
        json_f64_prec(sim.systematic_jaccard, 4),
        diffs.join(","),
        score(&precise_score(a)),
        score(&precise_score(b))
    ))
}

#[cfg(test)]
mod similarity_tests {
    use super::*;

    fn row(
        id: &str,
        modality: Modality,
        axis: Axis,
        passed: bool,
        kind: ErrorKind,
        seed: u64,
    ) -> PatternObservation {
        PatternObservation {
            task_id: id.into(),
            track: Track::Spatial,
            modality,
            family: "symmetry".into(),
            axis,
            level: 12,
            seed,
            passed,
            kind: if passed { ErrorKind::None } else { kind },
            content_error: Some(if passed { 0.0 } else { 0.9 }),
            form_error: Some(0.0),
        }
    }

    #[test]
    fn identical_models_similarity_100_disjoint_lower() {
        let mk = |kind: ErrorKind| -> Vec<PatternObservation> {
            (0..6u64)
                .map(|i| {
                    row(
                        &format!("t{i}"),
                        Modality::Text,
                        Axis::Permutation,
                        i >= 3,
                        kind,
                        100 + i,
                    )
                })
                .collect()
        };
        let a = mk(ErrorKind::Permutation);
        let same = full_comparison_json(&a, &a.clone(), false).unwrap();
        assert!(
            same.contains("\"observable_error_pattern_similarity_pct\":100.00"),
            "{same}"
        );
        // Deprecated alias carries the same (magnitude-aware) value.
        assert!(
            same.contains("\"thinking_similarity_pct\":100.00"),
            "{same}"
        );
        assert!(!same.contains("systematic_strengths"), "{same}");
        let b = mk(ErrorKind::Form);
        let cmp = compare_models(&a, &b, false).unwrap();
        let sim = observable_error_pattern_similarity(&cmp, &a, &b);
        // Same outcomes, disjoint patterns: agreement 1,
        // pattern-rate similarity 0, jaccard 0 -> 40%.
        assert_eq!(sim.pattern_rate_similarity, 0.0);
        assert!((sim.observable_error_pattern_similarity_pct - 40.0).abs() < 0.01);
        assert_eq!(sim.biggest_differences.len(), 2);
    }

    #[test]
    fn general_law_across_modalities() {
        // Permutation collapse systematic in text, programming, 3D.
        let mut rows = Vec::new();
        for (mi, modality) in [Modality::Text, Modality::Programming, Modality::Scene3d]
            .into_iter()
            .enumerate()
        {
            for i in 0..4u64 {
                rows.push(row(
                    &format!("m{mi}t{i}"),
                    modality,
                    Axis::Permutation,
                    false,
                    ErrorKind::Permutation,
                    1000 + mi as u64 * 100 + i,
                ));
            }
            rows.push(row(
                &format!("m{mi}ok"),
                modality,
                Axis::Permutation,
                true,
                ErrorKind::None,
                2000 + mi as u64,
            ));
        }
        let score = precise_score(&rows);
        assert_eq!(score.laws.len(), 1);
        assert_eq!(score.laws[0].modalities.len(), 3);
        assert_eq!(score.laws[0].occurrences, 12);
        assert!(score.laws[0].mean_weakness_pattern_strength > 0.5);
        assert_eq!(score.systematic_weakness_pattern_strengths.len(), 3);
        // Parse with modality field.
        let parsed = parse_pattern_observations(
            "x1:spatial:symmetry:permutation:12:7:0:permutation:blender",
        )
        .unwrap();
        assert_eq!(parsed[0].modality, Modality::Blender);
    }

    #[test]
    fn weakness_pattern_strength_weights_evidence() {
        let mk = |n: usize| PatternStat {
            key: PatternKey {
                modality: Modality::Text,
                track: "spatial".into(),
                family: "symmetry".into(),
                axis: Axis::Permutation,
                kind: ErrorKind::Permutation,
            },
            cell_trials: n,
            occurrences: n,
            rate: 1.0,
            mean_content_error: None,
            min_level: 1,
            max_level: 1,
            systematic: true,
        };
        assert!(weakness_pattern_strength(&mk(10)) > weakness_pattern_strength(&mk(3)));
        assert!((weakness_pattern_strength(&mk(10)) - 1.0).abs() < 1e-9);
    }

    #[test]
    fn pattern_rate_similarity_adversarial_properties() {
        // Identical, incl. identical non-trivial vectors.
        assert_eq!(pattern_rate_similarity(&[(0.8, 0.8), (0.2, 0.2)]), 1.0);
        // Both error-free.
        assert_eq!(pattern_rate_similarity(&[]), 1.0);
        assert_eq!(pattern_rate_similarity(&[(0.0, 0.0)]), 1.0);
        // Disjoint support = 0 at ANY magnitude (refutes
        // 1 - mean|x-y|, which scores the small case 0.99).
        assert_eq!(pattern_rate_similarity(&[(0.01, 0.0), (0.0, 0.01)]), 0.0);
        assert_eq!(pattern_rate_similarity(&[(1.0, 0.0), (0.0, 1.0)]), 0.0);
        // One error-free, other all-error: 0, not near 1.
        assert_eq!(pattern_rate_similarity(&[(0.0, 1.0), (0.0, 1.0)]), 0.0);
        // Same direction, 10x magnitude: NOT near 1 (cosine = 1).
        let ten_x = pattern_rate_similarity(&[(0.08, 0.80)]);
        assert!((ten_x - 0.1818).abs() < 0.001, "{ten_x}");
        assert!(ten_x < 0.25);
        // Symmetry and boundedness on a mixed case.
        let pairs = [(0.9, 0.1), (0.3, 0.7), (0.0, 0.5)];
        let swapped: Vec<(f64, f64)> = pairs.iter().map(|&(x, y)| (y, x)).collect();
        assert_eq!(
            pattern_rate_similarity(&pairs),
            pattern_rate_similarity(&swapped)
        );
        assert!((0.0..=1.0).contains(&pattern_rate_similarity(&pairs)));
        // Non-finite / out-of-range inputs cannot escape 0..=1.
        let dirty = pattern_rate_similarity(&[(f64::NAN, 0.5), (2.0, -1.0)]);
        assert!((0.0..=1.0).contains(&dirty), "{dirty}");
    }

    #[test]
    fn live_case_magnitude_gap_no_longer_inflated() {
        // Exact verified live case (Muse vs DeepSeek, 15 shared):
        // position 0.80 vs 0.0667, form 0.20 vs 0.0; outcome
        // agreement 0.0667, systematic Jaccard 0. Old cosine
        // 0.9701 inflated the weighted pct to 31.77.
        let sim = pattern_rate_similarity(&[(0.80, 0.0667), (0.20, 0.0)]);
        // Bray-Curtis: 2*0.0667 / (0.80+0.0667+0.20) = 0.1251.
        assert!((sim - 0.1251).abs() < 0.001, "{sim}");
        let pct = 100.0 * (0.4 * 0.0667 + 0.3 * sim + 0.3 * 0.0);
        assert!((pct - 6.42).abs() < 0.05, "{pct}");
        assert!(pct < 10.0, "bounded well below old 31.77: {pct}");
    }

    #[test]
    fn similarity_vectors_restricted_to_shared_tasks() {
        // Under allow_intersection, a pattern present only on a
        // non-shared task must not leak into the rate vectors.
        let shared_rows: Vec<PatternObservation> = (0..4u64)
            .map(|i| {
                row(
                    &format!("t{i}"),
                    Modality::Text,
                    Axis::Size,
                    false,
                    ErrorKind::Position,
                    100 + i,
                )
            })
            .collect();
        let mut a = shared_rows.clone();
        a.push(row(
            "only_a",
            Modality::Text,
            Axis::Form,
            false,
            ErrorKind::Form,
            999,
        ));
        let cmp = compare_models(&a, &shared_rows, true).unwrap();
        let sim = observable_error_pattern_similarity(&cmp, &a, &shared_rows);
        assert_eq!(sim.pattern_rate_similarity, 1.0);
        assert_eq!(sim.observable_error_pattern_similarity_pct, 100.0);
    }

    #[test]
    fn weakness_strength_json_never_reads_as_skill() {
        // A systematic position-error pattern at rate 0.8 must be
        // labelled weakness-pattern strength, with no bare
        // "systematic_strengths"/"strength" skill-like key.
        let a: Vec<PatternObservation> = (0..5u64)
            .map(|i| {
                row(
                    &format!("t{i}"),
                    Modality::Text,
                    Axis::Size,
                    i == 4,
                    ErrorKind::Position,
                    100 + i,
                )
            })
            .collect();
        let json = full_comparison_json(&a, &a.clone(), false).unwrap();
        assert!(
            json.contains("\"systematic_weakness_pattern_strengths\""),
            "{json}"
        );
        assert!(json.contains("\"weakness_pattern_strength\":"), "{json}");
        assert!(!json.contains("systematic_strengths"), "{json}");
        assert!(
            json.contains("\"kind\":\"observable_error_pattern_comparison\""),
            "{json}"
        );
        assert!(
            json.contains("not internal thinking or mechanism"),
            "{json}"
        );
    }

    use engine_core::json_has_bare_nonfinite_token as bare_nonfinite_20261220;

    #[test]
    fn valid_output_fingerprint_20261220() {
        let a: Vec<PatternObservation> = (0..5u64)
            .map(|i| {
                row(
                    &format!("t{i}"),
                    Modality::Text,
                    Axis::Size,
                    i == 4,
                    ErrorKind::Position,
                    100 + i,
                )
            })
            .collect();
        let cmp = ModelComparison {
            compared_tasks: 5,
            passes_a: 1,
            passes_b: 2,
            both_pass: 1,
            both_fail: 3,
            a_only: 0,
            b_only: 1,
            shared_weaknesses: vec!["w".into()],
            exclusive_a: vec![],
            exclusive_b: vec!["x".into()],
            pattern_rates: vec![("p".into(), 0.8, 0.2)],
        };
        let s = [
            attack_report_json(&a, 2),
            comparison_json(&cmp),
            attack_rounds_json(
                &[
                    AttackRound {
                        round: 1,
                        level: 10,
                        tasks: 5,
                        passes: 5,
                    },
                    AttackRound {
                        round: 2,
                        level: 14,
                        tasks: 5,
                        passes: 0,
                    },
                ],
                10,
            ),
            full_comparison_json(&a, &a.clone(), false).unwrap(),
        ]
        .join("\n");
        assert_eq!(
            (s.len(), engine_core::fnv1a(&s)),
            (4228, 14801669720484111779),
            "{s}"
        );
    }
    #[test]
    fn nonfinite_json_renders_null_20261220() {
        let mut a: Vec<PatternObservation> = (0..5u64)
            .map(|i| {
                row(
                    &format!("t{i}"),
                    Modality::Text,
                    Axis::Size,
                    i == 4,
                    ErrorKind::Position,
                    100 + i,
                )
            })
            .collect();
        for o in &mut a {
            o.content_error = Some(f64::NAN);
            o.form_error = Some(f64::INFINITY);
        }
        let s = attack_report_json(&a, 2);
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("\"mean_content_error\":null"), "{s}");
        let s = full_comparison_json(&a, &a.clone(), false).unwrap();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("\"mean_content_error\":null"), "{s}");
        assert!(s.contains("\"mean_form_error\":null"), "{s}");
        let cmp = ModelComparison {
            compared_tasks: 5,
            passes_a: 1,
            passes_b: 2,
            both_pass: 1,
            both_fail: 3,
            a_only: 0,
            b_only: 1,
            shared_weaknesses: vec![],
            exclusive_a: vec![],
            exclusive_b: vec![],
            pattern_rates: vec![("p".into(), f64::NAN, f64::INFINITY)],
        };
        let s = comparison_json(&cmp);
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("\"rate_a\":null"), "{s}");
        assert!(s.contains("\"gap\":null"), "{s}");
    }
}
