//! The extension contract and registry (Mohamed, 2026-12-18):
//! the engine must accept future complexity additions on top of
//! itself, without rebuilding and without disturbing seed
//! generation fairness or the one-proven-solution guarantee.
//!
//! Contract. Every extension provides:
//! * `generate(seed, params) -> ExtensionTask` — deterministic in
//!   the seed; the task carries its ideal answer, constructed
//!   with the task (witness-first, like every engine family);
//! * `score(task, answer) -> ExtensionScore` — verdict 1.0 iff
//!   the answer is exactly the ideal, with content/form
//!   diagnostics reported alongside, never instead;
//! * `uniqueness_obligation()` — a stated proof obligation: why
//!   the ideal is the *only* answer that can score verdict 1.0.
//!
//! Registry validation. Before an extension may enter a battery,
//! the registry probes it and checks the invariants the fixed
//! ruler depends on: determinism (same seed, same task), the
//! ideal passes with verdict 1.0, mutations of the ideal fail,
//! probe seeds give pairwise-distinct prompt+ideal pairs, and
//! every probed task claims `unique = true`. A failing extension
//! is rejected loudly with the violated invariant named; it can
//! never silently enter measurement.
//!
//! Batteries. [`Registry::generate_battery`] applies the same
//! strict-distinct discipline as the core battery: duplicate
//! prompt+ideal candidates advance the seed deterministically
//! and are counted; exhaustion of a finite task space is a loud
//! error, never an emitted collision (see
//! `lean/SeedDistinctness.lean`; preservation under extension is
//! proven in `lean/NoiseChannel.lean`).

use engine_core::json_str;
use std::collections::HashSet;

/// Parameters for one extension task: ordered `key=value` pairs.
/// Extensions parse and validate their own keys and must reject
/// unknown keys loudly (a mistyped parameter must never silently
/// fall back to a different measurement).
pub type ExtensionParams = Vec<(String, String)>;

/// Look up a parameter by key.
pub fn param<'a>(params: &'a ExtensionParams, key: &str) -> Option<&'a str> {
    params
        .iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v.as_str())
}

/// Reject parameter keys outside the extension's declared set.
pub fn reject_unknown_params(
    params: &ExtensionParams,
    allowed: &[&str],
    extension: &str,
) -> Result<(), String> {
    for (key, _) in params {
        if !allowed.contains(&key.as_str()) {
            return Err(format!(
                "unknown parameter {key:?} for extension {extension:?} (allowed: {})",
                allowed.join(", ")
            ));
        }
    }
    Ok(())
}

/// One task produced by an extension, with its ideal answer.
#[derive(Clone, Debug, PartialEq)]
pub struct ExtensionTask {
    /// Name of the producing extension.
    pub extension: String,
    /// Seed that generated this task (engine-private bookkeeping;
    /// never shown to the tested model).
    pub seed: u64,
    /// Parameters the task was generated with, so scoring can
    /// reconstruct any seed-derived pattern deterministically.
    pub params: ExtensionParams,
    /// The exact text shown to the tested model.
    pub prompt: String,
    /// The one proven correct answer.
    pub ideal: String,
    /// Whether the ideal is proven to be the unique answer that
    /// can score verdict 1.0. Headline measurement requires true.
    pub unique: bool,
    /// Engine-private diagnostics (plain question/answer, style,
    /// axes). Never part of the prompt.
    pub metadata: Vec<(String, String)>,
}

impl ExtensionTask {
    /// Metadata value by key.
    pub fn meta(&self, key: &str) -> Option<&str> {
        self.metadata
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v.as_str())
    }

    /// JSON form (same hand-rolled style as the rest of the CLI).
    pub fn to_json(&self) -> String {
        let params: Vec<String> = self
            .params
            .iter()
            .map(|(k, v)| format!("{}: {}", json_str(k), json_str(v)))
            .collect();
        let metadata: Vec<String> = self
            .metadata
            .iter()
            .map(|(k, v)| format!("{}: {}", json_str(k), json_str(v)))
            .collect();
        format!(
            "{{\"extension\": {}, \"seed\": {}, \"params\": {{{}}}, \"unique\": {}, \"prompt\": {}, \"ideal\": {}, \"metadata\": {{{}}}}}",
            json_str(&self.extension),
            self.seed,
            params.join(", "),
            self.unique,
            json_str(&self.prompt),
            json_str(&self.ideal),
            metadata.join(", ")
        )
    }
}

/// Score of one answer to an extension task.
#[derive(Clone, Debug, PartialEq)]
pub struct ExtensionScore {
    /// 1.0 iff the answer is exactly the ideal, else 0.0.
    pub verdict: f64,
    /// Content closeness in [0, 1] (what the answer says).
    pub content_score: f64,
    /// Form closeness in [0, 1] (how exactly it is encoded).
    pub form_score: f64,
    /// Diagnostic class, e.g. `exact`,
    /// `right_answer_wrong_encoding`,
    /// `wrong_answer_right_encoding`, `both_wrong`.
    pub classification: String,
    /// The answer decoded back to plain content, when the
    /// extension defines a decoding.
    pub decoded_answer: Option<String>,
}

impl ExtensionScore {
    /// Content error rate in [0, 1].
    pub fn content_error_rate(&self) -> f64 {
        1.0 - self.content_score
    }

    /// Form error rate in [0, 1].
    pub fn form_error_rate(&self) -> f64 {
        1.0 - self.form_score
    }

    /// JSON form.
    pub fn to_json(&self) -> String {
        let decoded = match &self.decoded_answer {
            Some(d) => json_str(d),
            None => "null".to_string(),
        };
        format!(
            "{{\"verdict\": {}, \"content_score\": {}, \"form_score\": {}, \"content_error_rate\": {}, \"form_error_rate\": {}, \"classification\": {}, \"decoded_answer\": {}}}",
            fmt_f64(self.verdict),
            fmt_f64(self.content_score),
            fmt_f64(self.form_score),
            fmt_f64(self.content_error_rate()),
            fmt_f64(self.form_error_rate()),
            json_str(&self.classification),
            decoded
        )
    }
}

/// JSON number for an f64 (integral values print without `.0`).
pub(crate) fn fmt_f64(x: f64) -> String {
    if x == x.trunc() && x.abs() < 1e15 {
        format!("{}", x as i64)
    } else {
        format!("{x}")
    }
}

/// The contract every complexity extension must satisfy.
///
/// Implementors must guarantee, and registry validation probes:
/// deterministic generation from the seed, an ideal constructed
/// with the task and proven unique (the stated obligation),
/// verdict 1.0 exactly for the ideal, and fresh distinct tasks
/// across seeds (strict-distinct batteries rely on it).
pub trait TaskExtension: Send + Sync {
    /// Stable registry name, e.g. `noise-channel`.
    fn name(&self) -> &str;

    /// One-line description of what the extension measures.
    fn description(&self) -> &str;

    /// The uniqueness proof obligation: why exactly one answer
    /// can score verdict 1.0, and where it is proven.
    fn uniqueness_obligation(&self) -> &str;

    /// Generate the task for `seed` under `params`,
    /// deterministically. Invalid parameters are a loud error.
    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String>;

    /// Score `answer` against `task`. Verdict 1.0 iff the answer
    /// is exactly the task's ideal.
    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String>;

    /// Whether a verdict-1 answer other than the canonical ideal
    /// is legitimate. Default: no — exactly one string passes.
    /// Extensions with a proven acceptance *class* (e.g. letter
    /// distortion, where the unstated position makes every valid
    /// one-letter distortion correct) override this and state
    /// the class in their uniqueness obligation.
    fn verdict_one_is_legitimate(&self, task: &ExtensionTask, answer: &str) -> bool {
        answer == task.ideal
    }

    /// Independently verify the task's uniqueness certificate.
    ///
    /// The default checks the executable contract surface: the
    /// task claims uniqueness, its ideal is the unique verdict-1
    /// answer among systematic mutations, and all reported
    /// scores are finite values in range. Extensions whose
    /// generator has a recipe/propagation certificate should
    /// override this with a checker that re-derives the ideal
    /// from the stated rules through a separate code path; the
    /// registry calls this before admission either way. This is
    /// the executable counterpart of `lean/CodeCertificate.lean`:
    /// acceptance proves uniqueness only under that file's
    /// explicit spec-encoding premises, never by itself.
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !task.unique || task.ideal.is_empty() {
            return Ok(false);
        }
        let ideal = self.score(task, &task.ideal)?;
        if ideal.verdict != 1.0 || !score_is_sane(&ideal) {
            return Ok(false);
        }
        for mutation in systematic_mutations(&task.ideal) {
            let score = self.score(task, &mutation)?;
            if (score.verdict == 1.0 && !self.verdict_one_is_legitimate(task, &mutation))
                || !score_is_sane(&score)
            {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A score is sane iff every component is finite, in range, and
/// the verdict is exactly the binary fixed-ruler verdict.
pub fn score_is_sane(score: &ExtensionScore) -> bool {
    (score.verdict == 0.0 || score.verdict == 1.0)
        && score.content_score.is_finite()
        && (0.0..=1.0).contains(&score.content_score)
        && score.form_score.is_finite()
        && (0.0..=1.0).contains(&score.form_score)
}

/// Deterministic adversarial mutations of an ideal answer:
/// append, prepend, truncate, delete middle char, swap first
/// two chars, replace first/last char, blank-line insertion.
/// Every returned string differs from `ideal`.
pub fn systematic_mutations(ideal: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut push = |candidate: String| {
        if candidate != ideal && !out.contains(&candidate) {
            out.push(candidate);
        }
    };
    push(format!("{ideal}!"));
    push(format!("!{ideal}"));
    push(format!("{ideal}\n"));
    push(format!("\n{ideal}"));
    let chars: Vec<char> = ideal.chars().collect();
    if chars.len() > 1 {
        push(chars[..chars.len() - 1].iter().collect());
        push(chars[1..].iter().collect());
        let mid = chars.len() / 2;
        push(
            chars
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != mid)
                .map(|(_, c)| *c)
                .collect(),
        );
        let mut swapped = chars.clone();
        swapped.swap(0, 1);
        push(swapped.iter().collect());
    }
    if let Some(first) = chars.first() {
        let replacement = if *first == '?' { '!' } else { '?' };
        push(
            std::iter::once(replacement)
                .chain(chars[1..].iter().copied())
                .collect(),
        );
    }
    if let Some(last) = chars.last() {
        let replacement = if *last == '?' { '!' } else { '?' };
        push(
            chars[..chars.len() - 1]
                .iter()
                .copied()
                .chain(std::iter::once(replacement))
                .collect(),
        );
    }
    out
}

/// Outcome of probing one extension against the contract.
#[derive(Clone, Debug)]
pub struct ValidationReport {
    /// Extension name.
    pub extension: String,
    /// True iff every invariant held on every probe seed.
    pub valid: bool,
    /// Number of probe seeds examined.
    pub probes: usize,
    /// Violated invariants, each named exactly. Empty iff valid.
    pub violations: Vec<String>,
}

impl ValidationReport {
    /// JSON form.
    pub fn to_json(&self) -> String {
        let violations: Vec<String> = self.violations.iter().map(|v| json_str(v)).collect();
        format!(
            "{{\"extension\": {}, \"valid\": {}, \"probes\": {}, \"violations\": [{}]}}",
            json_str(&self.extension),
            self.valid,
            self.probes,
            violations.join(", ")
        )
    }
}

/// A strict-distinct battery of extension tasks.
#[derive(Clone, Debug)]
pub struct ExtensionBattery {
    /// Extension name.
    pub extension: String,
    /// The emitted tasks, pairwise distinct in prompt+ideal.
    pub tasks: Vec<ExtensionTask>,
    /// Candidate seeds examined, including skipped duplicates.
    pub seeds_consumed: usize,
    /// Duplicate candidates skipped by strict-distinct rejection.
    pub seeds_skipped: usize,
}

impl ExtensionBattery {
    /// JSON form.
    pub fn to_json(&self) -> String {
        let entries: Vec<String> = self.tasks.iter().map(|t| t.to_json()).collect();
        format!(
            "{{\"extension\": {}, \"count\": {}, \"strict_distinct\": true, \"seeds_consumed\": {}, \"seeds_skipped\": {}, \"distinct_tasks\": {}, \"collisions\": 0, \"entries\": [{}]}}",
            json_str(&self.extension),
            self.tasks.len(),
            self.seeds_consumed,
            self.seeds_skipped,
            self.tasks.len(),
            entries.join(", ")
        )
    }
}

/// Registry of validated complexity extensions.
///
/// Registration alone does not admit an extension to measurement:
/// [`Registry::validate`] must pass, and
/// [`Registry::generate_battery`] re-validates before emitting.
#[derive(Default)]
pub struct Registry {
    extensions: Vec<Box<dyn TaskExtension>>,
}

impl Registry {
    /// Empty registry.
    pub fn new() -> Self {
        Registry {
            extensions: Vec::new(),
        }
    }

    /// Registry with every built-in extension registered.
    pub fn with_builtins() -> Self {
        let mut registry = Registry::new();
        // Registration of a built-in cannot collide with itself.
        let _ = registry.register(Box::new(crate::noise::NoiseChannel));
        let _ = registry.register(Box::new(crate::mixed::MixedLanguage));
        let _ = registry.register(Box::new(crate::glyph::GlyphDrawing));
        let _ = registry.register(Box::new(crate::distort::LetterDistortion));
        let _ = registry.register(Box::new(crate::crosslingual::Crosslingual));
        let _ = registry.register(Box::new(crate::relational::RelationalRules));
        let _ = registry.register(Box::new(crate::nested::NestedAttack));
        let _ = registry.register(Box::new(crate::mosaic::Mosaic));
        registry
    }

    /// Register an extension. Duplicate names are rejected:
    /// a name must identify exactly one measurement.
    pub fn register(&mut self, extension: Box<dyn TaskExtension>) -> Result<(), String> {
        if self.get(extension.name()).is_some() {
            return Err(format!(
                "extension {:?} is already registered",
                extension.name()
            ));
        }
        self.extensions.push(extension);
        Ok(())
    }

    /// Look up an extension by name.
    pub fn get(&self, name: &str) -> Option<&dyn TaskExtension> {
        self.extensions
            .iter()
            .find(|e| e.name() == name)
            .map(|e| e.as_ref())
    }

    /// Registered extension names, in registration order.
    pub fn names(&self) -> Vec<&str> {
        self.extensions.iter().map(|e| e.name()).collect()
    }

    /// Probe an extension against the contract invariants on
    /// `probe_seeds` consecutive seeds from `seed_start`, under
    /// default (empty) parameters.
    pub fn validate(
        &self,
        name: &str,
        seed_start: u64,
        probe_seeds: usize,
    ) -> Result<ValidationReport, String> {
        let extension = self
            .get(name)
            .ok_or_else(|| format!("unknown extension {name:?}"))?;
        let mut violations = Vec::new();
        let mut seen: HashSet<(String, String)> = HashSet::new();
        for i in 0..probe_seeds {
            let seed = seed_start + i as u64;
            let task = match extension.generate(seed, &Vec::new()) {
                Ok(task) => task,
                Err(e) => {
                    violations.push(format!("seed {seed}: generation failed: {e}"));
                    continue;
                }
            };
            // Determinism: same seed, same task, byte for byte.
            match extension.generate(seed, &Vec::new()) {
                Ok(again) if again.prompt == task.prompt && again.ideal == task.ideal => {}
                Ok(_) => violations.push(format!("seed {seed}: generation is not deterministic")),
                Err(e) => violations.push(format!("seed {seed}: regeneration failed: {e}")),
            }
            if !task.unique {
                violations.push(format!(
                    "seed {seed}: task does not claim a proven unique ideal"
                ));
            }
            if task.ideal.is_empty() {
                violations.push(format!("seed {seed}: ideal answer is empty"));
            }
            // Certificate: independently checked, not merely claimed.
            match extension.verify_certificate(&task) {
                Ok(true) => {}
                Ok(false) => violations.push(format!(
                    "seed {seed}: uniqueness certificate verification failed"
                )),
                Err(e) => violations.push(format!(
                    "seed {seed}: certificate verification errored: {e}"
                )),
            }
            // No answer/seed leak into the prompt (long ideals only:
            // a one-word ideal may legitimately occur in a question).
            if task.ideal.chars().count() >= 16 && task.prompt.contains(&task.ideal) {
                violations.push(format!("seed {seed}: prompt contains the ideal answer"));
            }
            if task.prompt.contains("SEED") || task.prompt.contains("TASK id") {
                violations.push(format!(
                    "seed {seed}: prompt leaks engine-private bookkeeping"
                ));
            }
            // The ideal passes, exactly.
            match extension.score(&task, &task.ideal) {
                Ok(score) if score.verdict == 1.0 && score_is_sane(&score) => {}
                Ok(score) => violations.push(format!(
                    "seed {seed}: ideal scored verdict {}, not 1",
                    score.verdict
                )),
                Err(e) => violations.push(format!("seed {seed}: scoring ideal failed: {e}")),
            }
            // Systematic mutations of the ideal all fail.
            for mutation in systematic_mutations(&task.ideal) {
                match extension.score(&task, &mutation) {
                    Ok(score)
                        if (score.verdict != 1.0
                            || extension.verdict_one_is_legitimate(&task, &mutation))
                            && score_is_sane(&score) => {}
                    Ok(score) => violations.push(format!(
                        "seed {seed}: mutated ideal scored verdict {} (sane={})",
                        score.verdict,
                        score_is_sane(&score)
                    )),
                    Err(e) => violations.push(format!("seed {seed}: scoring mutation failed: {e}")),
                }
            }
            // Fresh seeds, fresh tasks: no probe collisions.
            if !seen.insert((task.prompt.clone(), task.ideal.clone())) {
                violations.push(format!(
                    "seed {seed}: prompt+ideal duplicates an earlier probe seed"
                ));
            }
        }
        Ok(ValidationReport {
            extension: name.to_string(),
            valid: violations.is_empty(),
            probes: probe_seeds,
            violations,
        })
    }

    /// Generate a strict-distinct battery from a validated
    /// extension. Duplicate candidates advance the seed
    /// deterministically and are counted; if a slot cannot find a
    /// distinct task within `max_attempts_per_slot` candidates,
    /// generation fails loudly (finite-space exhaustion) instead
    /// of emitting a collision.
    pub fn generate_battery(
        &self,
        name: &str,
        seed_start: u64,
        count: usize,
        params: &ExtensionParams,
        max_attempts_per_slot: usize,
    ) -> Result<ExtensionBattery, String> {
        let report = self.validate(name, seed_start, 8)?;
        if !report.valid {
            return Err(format!(
                "extension {name:?} failed contract validation and cannot enter a battery: {}",
                report.violations.join("; ")
            ));
        }
        let extension = self
            .get(name)
            .ok_or_else(|| format!("unknown extension {name:?}"))?;
        let mut tasks = Vec::with_capacity(count);
        let mut seen: HashSet<(String, String)> = HashSet::new();
        let mut seeds_consumed = 0usize;
        let mut seeds_skipped = 0usize;
        for slot in 0..count {
            let requested_seed = seed_start + slot as u64;
            let mut accepted = None;
            for attempt in 0..max_attempts_per_slot {
                let seed = requested_seed + attempt as u64;
                seeds_consumed += 1;
                let task = extension.generate(seed, params)?;
                if seen.insert((task.prompt.clone(), task.ideal.clone())) {
                    accepted = Some(task);
                    break;
                }
                seeds_skipped += 1;
            }
            match accepted {
                Some(task) => tasks.push(task),
                None => {
                    return Err(format!(
                        "strict-distinct exhaustion at slot {slot}: {max_attempts_per_slot} candidate seeds examined from requested seed {requested_seed}, all duplicate; the extension task space under these parameters cannot supply {count} pairwise-distinct tasks (finite space, pigeonhole) — vary parameters or reduce count"
                    ));
                }
            }
        }
        Ok(ExtensionBattery {
            extension: name.to_string(),
            tasks,
            seeds_consumed,
            seeds_skipped,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A deliberately broken extension: constant task, lenient
    /// scoring. Validation must reject it on several invariants.
    struct BrokenExtension;

    impl TaskExtension for BrokenExtension {
        fn name(&self) -> &str {
            "broken"
        }
        fn description(&self) -> &str {
            "broken test double"
        }
        fn uniqueness_obligation(&self) -> &str {
            "none"
        }
        fn generate(&self, seed: u64, _params: &ExtensionParams) -> Result<ExtensionTask, String> {
            Ok(ExtensionTask {
                extension: "broken".into(),
                seed,
                params: Vec::new(),
                prompt: "same prompt".into(),
                ideal: "same ideal".into(),
                unique: false,
                metadata: Vec::new(),
            })
        }
        fn score(&self, _task: &ExtensionTask, _answer: &str) -> Result<ExtensionScore, String> {
            Ok(ExtensionScore {
                verdict: 1.0,
                content_score: 1.0,
                form_score: 1.0,
                classification: "exact".into(),
                decoded_answer: None,
            })
        }
    }

    #[test]
    fn registry_rejects_broken_extension() {
        let mut registry = Registry::new();
        registry.register(Box::new(BrokenExtension)).unwrap();
        let report = registry.validate("broken", 100, 4).unwrap();
        assert!(!report.valid);
        assert!(report.violations.len() >= 3, "{:?}", report.violations);
        assert!(registry
            .generate_battery("broken", 100, 2, &Vec::new(), 16)
            .is_err());
    }

    #[test]
    fn systematic_mutations_all_differ_and_cover_shapes() {
        for ideal in ["x", "ab", "R+ G#\nB@ Y%", "نور قمر سلام"] {
            let mutations = systematic_mutations(ideal);
            assert!(mutations.len() >= 5, "{ideal}: {mutations:?}");
            assert!(mutations.iter().all(|m| m != ideal));
            let mut dedup = mutations.clone();
            dedup.sort();
            dedup.dedup();
            assert_eq!(dedup.len(), mutations.len());
        }
    }

    #[test]
    fn score_sanity_rejects_nan_and_fractional_verdict() {
        let base = ExtensionScore {
            verdict: 1.0,
            content_score: 1.0,
            form_score: 1.0,
            classification: "exact".into(),
            decoded_answer: None,
        };
        assert!(score_is_sane(&base));
        for bad in [
            ExtensionScore {
                verdict: 0.5,
                ..base.clone()
            },
            ExtensionScore {
                content_score: f64::NAN,
                ..base.clone()
            },
            ExtensionScore {
                form_score: 1.5,
                ..base.clone()
            },
            ExtensionScore {
                content_score: -0.1,
                ..base.clone()
            },
        ] {
            assert!(!score_is_sane(&bad));
        }
    }

    #[test]
    fn registry_rejects_duplicate_names_and_unknown() {
        let mut registry = Registry::with_builtins();
        assert!(registry
            .register(Box::new(crate::noise::NoiseChannel))
            .is_err());
        assert!(registry.validate("nope", 0, 1).is_err());
    }
}
