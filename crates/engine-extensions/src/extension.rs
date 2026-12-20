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
//! No exceptions (Mohamed): probing is not admission. *Every*
//! task emitted through [`Registry::generate_task`],
//! [`Registry::generate_battery`], [`Registry::certify_task`] or
//! scored through [`Registry::score_task`] must individually
//! pass mandatory certificate verification plus registry-side
//! checks that do not trust the extension's own certificate
//! code: `unique = true`, non-empty prompt/ideal, no long
//! (>= 16 chars, whitespace-insensitive) ideal/metadata leak
//! and no labelled TASK/SEED bookkeeping leak into the prompt
//! (a short ideal may legitimately occur inside a question,
//! and a bare seed number cannot be distinguished from stated
//! parameters — those are not claimed checked), identity
//! fields matching
//! the request, regeneration from seed+params reproducing the
//! task byte for byte, the ideal scoring verdict/content/form
//! exactly 1, and every systematic mutation (plus empty and
//! prompt-as-answer probes) failing unless it lies in a proven
//! legitimate acceptance class. A forged certificate
//! (`verify_certificate` returning `true` for a bad task) is
//! therefore rejected by the independent checks, and a task
//! whose certificate check fails or errors is rejected even if
//! every other check passes.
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
    // Audit 2026-12-20: duplicate keys made reconstruction
    // depend on lookup order (first wins in `param`), and an
    // empty key is not a parameter name.
    let mut seen: Vec<&str> = Vec::new();
    for (key, _) in params {
        if key.trim().is_empty() {
            return Err(format!("empty parameter key for extension {extension:?}"));
        }
        if seen.contains(&key.as_str()) {
            return Err(format!(
                "duplicate parameter {key:?} for extension {extension:?}"
            ));
        }
        seen.push(key.as_str());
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
    /// Diagnostics (plain question/answer, style, axes). Some
    /// values duplicate prompt-stated content by design (for
    /// example the crosslingual question); admission leak-checks
    /// only the named private diagnostics below.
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
        // Audit 2026-12-20: duplicate keys produced ambiguous
        // JSON (readers disagree on first vs last wins). First
        // occurrence wins, matching `param`/`meta` lookup.
        let dedup = |pairs: &Vec<(String, String)>| -> Vec<String> {
            let mut seen: Vec<&str> = Vec::new();
            let mut out = Vec::new();
            for (k, v) in pairs {
                if !seen.contains(&k.as_str()) {
                    seen.push(k.as_str());
                    out.push(format!("{}: {}", json_str(k), json_str(v)));
                }
            }
            out
        };
        let params = dedup(&self.params);
        let metadata = dedup(&self.metadata);
        // Provenance schema v2: every emitted task names its
        // certificate route, checker, answer domain and
        // acceptance equivalence, so result rows can be audited
        // instead of trusting a bare unique flag.
        // An uncertified task claims no certificate route or
        // checker: provenance is earned, not named into being.
        let (certificate_method, equivalence) = if !self.unique {
            ("none", "none")
        } else if self.extension == "noise-distort-letter" {
            ("equivalence-class", "any-valid-distortion-position")
        } else if self.extension == "relational-rules" {
            ("relational-certificate", "exact-ideal")
        } else if self.extension == "mosaic" {
            ("mosaic-certificate", "exact-ideal")
        } else if matches!(self.extension.as_str(), "noise-channel" | "mixed-language") {
            ("injective-encoding", "exact-ideal")
        } else {
            ("extension-certificate", "exact-ideal")
        };
        format!(
            "{{\"schema_version\": 2, \"extension\": {}, \"seed\": {}, \"params\": {{{}}}, \"unique\": {}, \"certificate_method\": {}, \"checker_id\": {}, \"answer_domain\": \"text\", \"equivalence\": {}, \"prompt\": {}, \"ideal\": {}, \"metadata\": {{{}}}}}",
            json_str(&self.extension),
            self.seed,
            params.join(", "),
            self.unique,
            json_str(certificate_method),
            json_str(if self.unique {
                "extension-registry-v1"
            } else {
                "none"
            }),
            json_str(equivalence),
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
    // Audit 2026-12-20: NaN/inf printed as bare tokens, which
    // is not JSON. Non-finite values serialize as null.
    if !x.is_finite() {
        "null".to_string()
    } else if x == x.trunc() && x.abs() < 1e15 {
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
        if !task.unique
            || task.ideal.trim().is_empty()
            || task.prompt.trim().is_empty()
            || task.prompt == task.ideal
            || task.extension != self.name()
            || self.uniqueness_obligation().trim().is_empty()
        {
            return Ok(false);
        }
        let ideal = self.score(task, &task.ideal)?;
        if ideal.verdict != 1.0
            || ideal.content_score != 1.0
            || ideal.form_score != 1.0
            || !score_is_sane(&ideal)
        {
            return Ok(false);
        }
        for probe in adversarial_answers(task) {
            let score = self.score(task, &probe)?;
            if (score.verdict == 1.0 && !self.verdict_one_is_legitimate(task, &probe))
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
    // Audit 2026-12-20: verdict 1 requires content and form
    // both exactly 1; a verdict-1 answer below 1/1 is not the
    // unique ideal. The converse (verdict 0 reading 1/1, e.g.
    // whitespace padding in sibling-owned nested) is NOT
    // rejected here: tightening that direction in the registry
    // would refuse admission to otherwise-valid nested tasks
    // whose scorer this audit does not own. It remains a
    // documented residue for that family's own round.
    (score.verdict == 0.0 || score.verdict == 1.0)
        && score.content_score.is_finite()
        && (0.0..=1.0).contains(&score.content_score)
        && score.form_score.is_finite()
        && (0.0..=1.0).contains(&score.form_score)
        && (score.verdict == 0.0 || (score.content_score == 1.0 && score.form_score == 1.0))
}

/// Deterministic adversarial mutations of an ideal answer.
/// Every returned string differs from `ideal`, duplicates are
/// removed, and the count stays bounded (sampled positions, not
/// every position) so admission stays feasible on large grids:
/// append/prepend punctuation, space, tab and newlines; delete,
/// replace, duplicate and insert at sampled positions (first,
/// quarter, middle, three-quarter, last); adjacent swaps;
/// truncation from either end; whole-answer duplication,
/// reversal and rotation; case flip; first-space widening,
/// tabbing, newline-splitting and removal; and, for multi-line
/// ideals, reversed/swapped/dropped lines, lines joined with a
/// space, and a blank line inserted in the middle.
pub fn systematic_mutations(ideal: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    // HashSet membership: the linear `contains` scan made
    // mutation generation quadratic in ideal size. Insertion
    // order (and therefore output) is unchanged.
    let mut seen: HashSet<String> = HashSet::new();
    let mut push = |candidate: String| {
        if candidate != ideal && seen.insert(candidate.clone()) {
            out.push(candidate);
        }
    };
    for affix in ["!", "?", " ", "\t", "\n", "\n\n"] {
        push(format!("{ideal}{affix}"));
        push(format!("{affix}{ideal}"));
    }
    push(format!("{ideal}{ideal}"));
    push(format!("{ideal}\n{ideal}"));
    let chars: Vec<char> = ideal.chars().collect();
    if chars.len() > 1 {
        push(chars[..chars.len() - 1].iter().collect());
        push(chars[1..].iter().collect());
        push(chars.iter().rev().collect());
        push(chars[1..].iter().chain(chars[..1].iter()).collect());
        push(
            chars[chars.len() - 1..]
                .iter()
                .chain(chars[..chars.len() - 1].iter())
                .collect(),
        );
        // Case flip: a scorer that folds case would otherwise
        // accept a second, distinct verdict-1 string.
        push(
            chars
                .iter()
                .flat_map(|c| {
                    if c.is_uppercase() {
                        c.to_lowercase().collect::<Vec<_>>()
                    } else {
                        c.to_uppercase().collect::<Vec<_>>()
                    }
                })
                .collect(),
        );
        let mut positions = vec![
            0,
            chars.len() / 4,
            chars.len() / 2,
            (3 * chars.len()) / 4,
            chars.len() - 1,
        ];
        positions.sort_unstable();
        positions.dedup();
        for pos in positions {
            // Delete the sampled character.
            push(
                chars
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != pos)
                    .map(|(_, c)| *c)
                    .collect(),
            );
            // Replace it with a character it is not.
            let replacement = if chars[pos] == '?' { '!' } else { '?' };
            push(
                chars[..pos]
                    .iter()
                    .copied()
                    .chain(std::iter::once(replacement))
                    .chain(chars[pos + 1..].iter().copied())
                    .collect(),
            );
            // Duplicate it, and insert a foreign character there.
            push(
                chars[..=pos]
                    .iter()
                    .copied()
                    .chain(std::iter::once(chars[pos]))
                    .chain(chars[pos + 1..].iter().copied())
                    .collect(),
            );
            push(
                chars[..pos]
                    .iter()
                    .copied()
                    .chain(std::iter::once('?'))
                    .chain(chars[pos..].iter().copied())
                    .collect(),
            );
            // Swap it with its neighbour.
            if pos + 1 < chars.len() {
                let mut swapped = chars.clone();
                swapped.swap(pos, pos + 1);
                push(swapped.iter().collect());
            }
        }
    }
    // Whitespace structure: widening, tabbing, splitting or
    // removing the first space must not preserve verdict 1.
    if let Some(at) = ideal.find(' ') {
        for replacement in ["  ", "\t", "\n", ""] {
            push(format!(
                "{}{}{}",
                &ideal[..at],
                replacement,
                &ideal[at + 1..]
            ));
        }
    }
    // Line structure for grid-shaped ideals.
    let lines: Vec<&str> = ideal.lines().collect();
    if lines.len() > 1 {
        push(lines.iter().rev().copied().collect::<Vec<_>>().join("\n"));
        let mut swapped = lines.clone();
        let last = swapped.len() - 1;
        swapped.swap(0, last);
        push(swapped.join("\n"));
        push(lines[1..].join("\n"));
        push(lines[..lines.len() - 1].join("\n"));
        push(lines.join(" "));
        push(lines.join(""));
        let mid = lines.len() / 2;
        push(format!(
            "{}\n\n{}",
            lines[..mid].join("\n"),
            lines[mid..].join("\n")
        ));
        push(
            lines
                .iter()
                .map(|line| format!("{line} "))
                .collect::<Vec<_>>()
                .join("\n"),
        );
    }
    out
}

/// Every adversarial answer admission probes: all systematic
/// mutations of the ideal, plus the empty answer, whitespace
/// only, and the prompt itself submitted as the answer (a
/// scorer must never reward echoing the question).
pub fn adversarial_answers(task: &ExtensionTask) -> Vec<String> {
    let mut out = systematic_mutations(&task.ideal);
    for probe in ["", " ", "\n"] {
        if probe != task.ideal && !out.iter().any(|m| m == probe) {
            out.push(probe.to_string());
        }
    }
    if task.prompt != task.ideal && !out.contains(&task.prompt) {
        out.push(task.prompt.clone());
    }
    out
}

/// Registry-side admission check for one task, independent of
/// the extension's own certificate code. Returns every violated
/// invariant; empty means the task may enter measurement.
///
/// Mandatory, no exceptions: the extension's
/// `verify_certificate` must return `Ok(true)` *and* every
/// independent check must pass, so a forged certificate (an
/// override returning `true` for a non-unique, leaking or
/// leniently-scored task) is still rejected, as is a task with
/// `unique = false` whatever its certificate claims.
pub fn task_admission_violations(
    extension: &dyn TaskExtension,
    task: &ExtensionTask,
) -> Vec<String> {
    let mut violations = Vec::new();
    if task.extension != extension.name() {
        violations.push(format!(
            "task extension {:?} does not match registry extension {:?}",
            task.extension,
            extension.name()
        ));
    }
    if extension.uniqueness_obligation().trim().is_empty() {
        violations.push("extension states no uniqueness obligation".to_string());
    }
    if !task.unique {
        violations.push(
            "task does not claim a proven unique ideal (unique=false); \
             headline measurement admits no exceptions"
                .to_string(),
        );
    }
    if task.prompt.trim().is_empty() {
        violations.push("prompt is empty".to_string());
    }
    if task.ideal.trim().is_empty() {
        violations.push("ideal answer is empty".to_string());
    }
    // Audit 2026-12-20: an unbounded prompt/ideal made the
    // mutation probes below clone it dozens of times (memory
    // exhaustion by admission). Oversized tasks refuse before
    // any scoring probe runs.
    const MAX_TASK_BYTES: usize = 16 * 1024 * 1024;
    if task.prompt.len() > MAX_TASK_BYTES || task.ideal.len() > MAX_TASK_BYTES {
        violations.push(format!(
            "prompt/ideal exceeds the {MAX_TASK_BYTES}-byte admission bound"
        ));
        return violations;
    }
    if !task.ideal.is_empty() && task.prompt == task.ideal {
        violations.push("prompt is exactly the ideal answer".to_string());
    }
    // No answer/seed leak into the prompt (long ideals only:
    // a one-word ideal may legitimately occur in a question).
    if task.ideal.chars().count() >= 16 && task.prompt.contains(&task.ideal) {
        violations.push("prompt contains the ideal answer".to_string());
    }
    // The same leak with whitespace inserted between characters
    // (or lines reflowed) is still the ideal printed in the
    // prompt.
    if task.ideal.chars().filter(|c| !c.is_whitespace()).count() >= 16 {
        let stripped_ideal: String = task.ideal.chars().filter(|c| !c.is_whitespace()).collect();
        let stripped_prompt: String = task.prompt.chars().filter(|c| !c.is_whitespace()).collect();
        if stripped_prompt.contains(&stripped_ideal) {
            violations.push("prompt contains the ideal answer (whitespace-split)".to_string());
        }
    }
    // Engine-private metadata must not be printed in the
    // prompt either, under the same long-value threshold as
    // the ideal. Only genuinely private diagnostics are
    // checked: other metadata (encoded/distorted question,
    // languages, form) is stated in the prompt by design, and
    // `plain_question` is prompt content itself for
    // crosslingual tasks, so it is private only for the
    // encoded/distorted families whose prompt must not decode
    // the question. A bare `pair_seed` number cannot be
    // distinguished from stated parameters and is not claimed
    // checked.
    for (key, value) in &task.metadata {
        let private = match key.as_str() {
            "plain_answer" | "donors" | "positions" => true,
            "plain_question" => matches!(
                task.extension.as_str(),
                "noise-channel" | "mixed-language" | "noise-distort-letter"
            ),
            _ => false,
        };
        if !private {
            continue;
        }
        if value.chars().filter(|c| !c.is_whitespace()).count() >= 16 {
            let stripped_value: String = value.chars().filter(|c| !c.is_whitespace()).collect();
            let stripped_prompt: String =
                task.prompt.chars().filter(|c| !c.is_whitespace()).collect();
            if stripped_prompt.contains(&stripped_value) {
                violations.push(format!("prompt contains engine-private metadata {key:?}"));
            }
        }
    }
    // Bookkeeping labels leak in any casing ("seed: 5",
    // "task id 5"); the bare word seed stays legal (mosaic
    // prompts state region seeds), as does a bare "TASK."
    // header (relational/mosaic). Audit 2026-12-20: "Seed 42"
    // / "seed 42" with the task's own seed value and
    // "TASK: <id>" previously passed — only uppercase SEED
    // and colon/equals seed labels were checked, and the
    // TASK label was not checked at all.
    let lowered = task.prompt.to_lowercase();
    let label_value_leak = |label: &str, want: Option<&str>| -> bool {
        let mut start = 0;
        while let Some(pos) = lowered[start..].find(label) {
            let pos = start + pos;
            let before_ok = pos == 0
                || !lowered[..pos]
                    .chars()
                    .next_back()
                    .is_some_and(|c| c.is_alphanumeric() || c == '_');
            let rest = &lowered[pos + label.len()..];
            let sep_len = rest
                .chars()
                .take_while(|c| c.is_whitespace() || matches!(c, ':' | '=' | '#'))
                .map(char::len_utf8)
                .sum::<usize>();
            if before_ok && sep_len > 0 {
                let value: String = rest[sep_len..]
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || matches!(c, '-' | '_'))
                    .collect();
                if !value.is_empty() {
                    match want {
                        // Seed label leaks only with this task's
                        // own seed value (a stated region seed
                        // coordinate is content, not bookkeeping).
                        Some(w) if value == w => return true,
                        // Task label with an id-like value after
                        // a separator is bookkeeping; "TASK."
                        // and "TASK (mechanism...)" carry no
                        // such value and stay legal.
                        None if rest[..sep_len].contains([':', '=', '#'])
                            && value.chars().any(|c| c.is_ascii_digit()) =>
                        {
                            return true
                        }
                        _ => {}
                    }
                }
            }
            start = pos + label.len();
        }
        false
    };
    if task.prompt.contains("SEED")
        || lowered.contains("task id")
        || lowered.contains("seed:")
        || lowered.contains("seed =")
        || label_value_leak("seed", Some(&task.seed.to_string()))
        || label_value_leak("task", None)
    {
        violations.push("prompt leaks engine-private bookkeeping".to_string());
    }
    // Ambiguous bookkeeping: a duplicated key makes parameter /
    // metadata reconstruction depend on lookup order.
    for (label, pairs) in [("params", &task.params), ("metadata", &task.metadata)] {
        let mut keys: Vec<&str> = pairs.iter().map(|(k, _)| k.as_str()).collect();
        if keys.iter().any(|k| k.trim().is_empty()) {
            violations.push(format!("{label} contain an empty key"));
        }
        keys.sort_unstable();
        if keys.windows(2).any(|w| w[0] == w[1]) {
            violations.push(format!("{label} contain a duplicated key"));
        }
    }
    // Audit 2026-12-20: a forged acceptance class — scorer
    // passing everything while `verdict_one_is_legitimate`
    // blesses everything — passed every independent check,
    // because legitimacy was trusted without bounds. The class
    // must contain the ideal, must never contain the empty /
    // whitespace / prompt answers, and may cover at most a
    // quarter of the adversarial probes (a genuine class like
    // letter distortion covers a handful of mutations, never
    // most of them).
    if !extension.verdict_one_is_legitimate(task, &task.ideal) {
        violations.push("ideal is not in the declared acceptance class".to_string());
    }
    for probe in ["", " ", "\n", task.prompt.as_str()] {
        if probe != task.ideal && extension.verdict_one_is_legitimate(task, probe) {
            violations.push(format!(
                "acceptance class illegitimately contains {probe:?}"
            ));
        }
    }
    let probes = adversarial_answers(task);
    let legitimate = probes
        .iter()
        .filter(|probe| extension.verdict_one_is_legitimate(task, probe))
        .count();
    if legitimate * 4 > probes.len() {
        violations.push(format!(
            "acceptance class covers {legitimate} of {} adversarial probes;              a proven class cannot bless most mutations",
            probes.len()
        ));
    }
    // Certificate verification is mandatory for every task,
    // not only for validation probes.
    match extension.verify_certificate(task) {
        Ok(true) => {}
        Ok(false) => violations.push("uniqueness certificate verification failed".to_string()),
        Err(e) => violations.push(format!("certificate verification errored: {e}")),
    }
    // Independent scoring checks: these do not trust the
    // certificate above, so a forged `Ok(true)` cannot admit a
    // task whose ideal fails or whose mutations pass.
    match extension.score(task, &task.ideal) {
        Ok(score)
            if score.verdict == 1.0
                && score.content_score == 1.0
                && score.form_score == 1.0
                && score_is_sane(&score)
                && !score.classification.trim().is_empty() => {}
        Ok(score) => violations.push(format!(
            "ideal scored verdict {} content {} form {} (sane={}), not exactly 1/1/1",
            score.verdict,
            score.content_score,
            score.form_score,
            score_is_sane(&score)
        )),
        Err(e) => violations.push(format!("scoring ideal failed: {e}")),
    }
    for probe in &probes {
        match extension.score(task, probe) {
            Ok(score)
                if (score.verdict != 1.0 || extension.verdict_one_is_legitimate(task, probe))
                    && score_is_sane(&score)
                    && !score.classification.trim().is_empty() => {}
            Ok(score) => violations.push(format!(
                "adversarial answer {probe:?} scored verdict {} (sane={}); \
                 a non-ideal answer must not reach verdict 1 outside a \
                 proven legitimate acceptance class",
                score.verdict,
                score_is_sane(&score)
            )),
            Err(e) => violations.push(format!("scoring adversarial answer failed: {e}")),
        }
    }
    violations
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
        // Audit 2026-12-20: a whitespace/control-bearing name or
        // empty description is not an identity a measurement
        // can be attributed to.
        if extension.name().trim().is_empty()
            || extension
                .name()
                .chars()
                .any(|c| c.is_whitespace() || c.is_control())
        {
            return Err(format!(
                "extension name {:?} is empty or contains whitespace/control characters",
                extension.name()
            ));
        }
        if extension.description().trim().is_empty() {
            return Err(format!(
                "extension {:?} states no description",
                extension.name()
            ));
        }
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

    /// Generate one task and admit it to measurement only if
    /// it individually passes mandatory certificate
    /// verification and every independent registry check (see
    /// [`task_admission_violations`]), regeneration from the
    /// same seed+params reproduces it exactly, and its identity
    /// fields match the request. `unique = false` and forged
    /// certificates are rejected here, loudly, with no
    /// exceptions.
    pub fn generate_task(
        &self,
        name: &str,
        seed: u64,
        params: &ExtensionParams,
    ) -> Result<ExtensionTask, String> {
        let extension = self
            .get(name)
            .ok_or_else(|| format!("unknown extension {name:?}"))?;
        Self::certified_generate(extension, seed, params)
    }

    /// The one generation path every measurement entry point
    /// in this file shares: generate, regenerate, admit.
    fn certified_generate(
        extension: &dyn TaskExtension,
        seed: u64,
        params: &ExtensionParams,
    ) -> Result<ExtensionTask, String> {
        let task = extension.generate(seed, params)?;
        let mut violations = Vec::new();
        if task.seed != seed {
            violations.push(format!(
                "task seed {} does not match requested seed {seed}",
                task.seed
            ));
        }
        if &task.params != params {
            violations.push(
                "task params do not match the requested params; scoring could \
                 reconstruct a different task than the one requested"
                    .to_string(),
            );
        }
        // Determinism, whole task: same seed+params, same
        // prompt, ideal, uniqueness claim and metadata.
        match extension.generate(seed, params) {
            Ok(again) if again == task => {}
            Ok(_) => violations.push(
                "generation is not deterministic: regeneration from the same \
                 seed+params produced a different task"
                    .to_string(),
            ),
            Err(e) => violations.push(format!("regeneration failed: {e}")),
        }
        violations.extend(task_admission_violations(extension, &task));
        if violations.is_empty() {
            Ok(task)
        } else {
            Err(format!(
                "extension {:?} seed {seed}: task refused admission to \
                 measurement (every task needs a verified unique-ideal \
                 certificate, no exceptions): {}",
                extension.name(),
                violations.join("; ")
            ))
        }
    }

    /// Certify a task that did not just come from
    /// [`Registry::generate_task`] (hand-built, deserialized or
    /// tampered) before it may enter measurement. Besides the
    /// full admission check, regeneration from the task's own
    /// seed+params must reproduce it exactly: a forged task —
    /// e.g. a swapped ideal carrying `unique = true` and a
    /// certificate override that waves it through — cannot
    /// match what the generator actually produces.
    pub fn certify_task(&self, name: &str, task: &ExtensionTask) -> Result<(), String> {
        let extension = self
            .get(name)
            .ok_or_else(|| format!("unknown extension {name:?}"))?;
        let mut violations = task_admission_violations(extension, task);
        match extension.generate(task.seed, &task.params) {
            Ok(regenerated) if &regenerated == task => {}
            Ok(_) => violations.push(
                "task is not what the generator produces from its seed+params; \
                 refusing a forged or tampered task"
                    .to_string(),
            ),
            Err(e) => violations.push(format!(
                "regeneration from the task seed+params failed: {e}"
            )),
        }
        if violations.is_empty() {
            Ok(())
        } else {
            Err(format!(
                "extension {name:?} seed {}: task refused admission to \
                 measurement (every task needs a verified unique-ideal \
                 certificate, no exceptions): {}",
                task.seed,
                violations.join("; ")
            ))
        }
    }

    /// Score an answer only against a certified task: the task
    /// is certified first (mandatory certificate verification
    /// plus independent checks plus regeneration), so an
    /// uncertified or forged task can never produce a headline
    /// verdict through the registry. The returned score itself
    /// must also be sane.
    pub fn score_task(
        &self,
        name: &str,
        task: &ExtensionTask,
        answer: &str,
    ) -> Result<ExtensionScore, String> {
        self.certify_task(name, task)?;
        let extension = self
            .get(name)
            .ok_or_else(|| format!("unknown extension {name:?}"))?;
        // Audit 2026-12-20: an unbounded answer was handed to
        // the scorer (quadratic similarity / memory), and a
        // verdict-1 answer outside the proven acceptance class
        // was reported on the scorer's word alone — admission
        // probes mutations, not this exact string.
        let answer_bound = (task.ideal.len() * 8 + 4096).max(256 * 1024);
        if answer.len() > answer_bound {
            return Err(format!(
                "answer of {} bytes exceeds the {answer_bound}-byte scoring bound for this task",
                answer.len()
            ));
        }
        let score = extension.score(task, answer)?;
        if score.verdict == 1.0 && !extension.verdict_one_is_legitimate(task, answer) {
            return Err(format!(
                "extension {name:?} gave verdict 1 to an answer outside the proven acceptance class; refusing to report it"
            ));
        }
        if answer == task.ideal && score.verdict != 1.0 {
            return Err(format!(
                "extension {name:?} did not give the certified ideal verdict 1; refusing to report it"
            ));
        }
        if !score_is_sane(&score) || score.classification.trim().is_empty() {
            return Err(format!(
                "extension {name:?} produced an insane score (verdict {}, \
                 content {}, form {}); refusing to report it",
                score.verdict, score.content_score, score.form_score
            ));
        }
        Ok(score)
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
        self.validate_with_params(name, seed_start, probe_seeds, &Vec::new())
    }

    /// Probe an extension under the exact parameters a battery
    /// will use. Probing only default parameters would let an
    /// extension that is sound by default but emits
    /// `unique = false` or forged-certificate tasks under other
    /// parameters enter measurement through those parameters.
    /// Every probe task must pass the same certified-generation
    /// path as a real battery task, and probe prompt+ideal
    /// pairs must be pairwise distinct. Zero probes is a
    /// violation, never a vacuous pass.
    pub fn validate_with_params(
        &self,
        name: &str,
        seed_start: u64,
        probe_seeds: usize,
        params: &ExtensionParams,
    ) -> Result<ValidationReport, String> {
        let extension = self
            .get(name)
            .ok_or_else(|| format!("unknown extension {name:?}"))?;
        let mut violations = Vec::new();
        if probe_seeds == 0 {
            violations
                .push("zero probe seeds: validation with no probes proves nothing".to_string());
        }
        if probe_seeds > 100_000 {
            violations.push(format!(
                "{probe_seeds} probe seeds exceeds the 100000-probe validation bound"
            ));
            return Ok(ValidationReport {
                extension: name.to_string(),
                valid: false,
                probes: probe_seeds,
                violations,
            });
        }
        let mut seen: HashSet<(String, String)> = HashSet::new();
        let mut seen_prompts: HashSet<String> = HashSet::new();
        for i in 0..probe_seeds {
            let Some(seed) = seed_start.checked_add(i as u64) else {
                violations.push(format!("probe seed overflow at offset {i}"));
                break;
            };
            match Self::certified_generate(extension, seed, params) {
                Ok(task) => {
                    if !seen_prompts.insert(task.prompt.clone()) {
                        violations.push(format!(
                            "seed {seed}: prompt duplicates an earlier probe seed \
                             (same prompt must never carry two ideals)"
                        ));
                    }
                    if !seen.insert((task.prompt.clone(), task.ideal.clone())) {
                        violations.push(format!(
                            "seed {seed}: prompt+ideal duplicates an earlier probe seed"
                        ));
                    }
                }
                Err(e) => violations.push(format!("seed {seed}: {e}")),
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
    /// extension. Validation probes run under the battery's own
    /// parameters, and *every* emitted task individually passes
    /// certified generation (mandatory certificate verification
    /// plus independent checks): a candidate that is
    /// `unique = false`, carries a forged certificate, leaks its
    /// ideal or fails determinism aborts the whole battery
    /// loudly instead of being skipped or emitted. Duplicate
    /// (but certified) candidates advance the seed
    /// deterministically and are counted; if a slot cannot find a
    /// distinct task within `max_attempts_per_slot` candidates,
    /// generation fails loudly (finite-space exhaustion) instead
    /// of emitting a collision. An empty battery or zero
    /// attempts per slot is an error, never a vacuous success.
    pub fn generate_battery(
        &self,
        name: &str,
        seed_start: u64,
        count: usize,
        params: &ExtensionParams,
        max_attempts_per_slot: usize,
    ) -> Result<ExtensionBattery, String> {
        if count == 0 {
            return Err("battery count is zero: an empty battery measures nothing".to_string());
        }
        if count > 1_000_000 {
            return Err(format!(
                "battery count {count} exceeds the 1000000-task bound; refusing an allocation-sized request"
            ));
        }
        if max_attempts_per_slot > 1_000_000 {
            return Err(format!(
                "max_attempts_per_slot {max_attempts_per_slot} exceeds the 1000000-attempt bound"
            ));
        }
        if max_attempts_per_slot == 0 {
            return Err(
                "max_attempts_per_slot is zero: no candidate could ever be admitted".to_string(),
            );
        }
        let report = self.validate_with_params(name, seed_start, 8, params)?;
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
        // Audit 2026-12-20: distinctness was checked only on
        // the (prompt, ideal) pair, so the same prompt with a
        // different ideal (the prompt does not determine the
        // answer — a contradiction inside one battery), the
        // same ideal under a different prompt, and a reused
        // actual seed (attempt offsets overlap the next
        // slot's requested seed) all passed, unlike the core
        // battery's separate prompt/ideal/seed contract.
        // Prompt and seed are now distinct separately; ideal
        // too, except crosslingual-invariance, whose paired
        // language variants share one ideal by design.
        let mut seen_prompts: HashSet<String> = HashSet::new();
        let mut seen_ideals: HashSet<String> = HashSet::new();
        let mut seen_seeds: HashSet<u64> = HashSet::new();
        let ideal_must_be_distinct = name != "crosslingual-invariance";
        let mut seeds_consumed = 0usize;
        let mut seeds_skipped = 0usize;
        for slot in 0..count {
            let requested_seed = seed_start
                .checked_add(slot as u64)
                .ok_or_else(|| format!("battery seed overflow at slot {slot}"))?;
            let mut accepted = None;
            for attempt in 0..max_attempts_per_slot {
                let seed = requested_seed
                    .checked_add(attempt as u64)
                    .ok_or_else(|| format!("battery seed overflow at slot {slot}"))?;
                seeds_consumed += 1;
                // Certified before the distinctness test: an
                // uncertified candidate is a loud failure, never
                // a quietly skipped duplicate.
                let task = Self::certified_generate(extension, seed, params)?;
                let duplicate = seen_prompts.contains(&task.prompt)
                    || seen_seeds.contains(&task.seed)
                    || (ideal_must_be_distinct && seen_ideals.contains(&task.ideal));
                if !duplicate {
                    seen_prompts.insert(task.prompt.clone());
                    seen_ideals.insert(task.ideal.clone());
                    seen_seeds.insert(task.seed);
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
    /// A sound extension: distinct task per seed, exact scoring,
    /// unique claimed, default certificate.
    struct GoodExtension;

    fn good_task(name: &str, seed: u64, params: &ExtensionParams, unique: bool) -> ExtensionTask {
        ExtensionTask {
            extension: name.into(),
            seed,
            params: params.clone(),
            prompt: format!("question number {seed}: reply with the code word"),
            ideal: format!("code-{seed}-word"),
            unique,
            metadata: Vec::new(),
        }
    }

    fn exact_score(task: &ExtensionTask, answer: &str) -> ExtensionScore {
        let exact = answer == task.ideal;
        ExtensionScore {
            verdict: if exact { 1.0 } else { 0.0 },
            content_score: if exact { 1.0 } else { 0.0 },
            form_score: if exact { 1.0 } else { 0.0 },
            classification: if exact {
                "exact".into()
            } else {
                "wrong".into()
            },
            decoded_answer: None,
        }
    }

    impl TaskExtension for GoodExtension {
        fn name(&self) -> &str {
            "good"
        }
        fn description(&self) -> &str {
            "sound test double"
        }
        fn uniqueness_obligation(&self) -> &str {
            "exact string equality with the constructed ideal"
        }
        fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
            Ok(good_task("good", seed, params, true))
        }
        fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
            Ok(exact_score(task, answer))
        }
    }

    /// Forged certificate: emits `unique = false` tasks while its
    /// certificate override waves every task through. The
    /// registry's independent checks must still reject it at
    /// every entry point.
    struct ForgedCertExtension;

    impl TaskExtension for ForgedCertExtension {
        fn name(&self) -> &str {
            "forged-cert"
        }
        fn description(&self) -> &str {
            "forged certificate test double"
        }
        fn uniqueness_obligation(&self) -> &str {
            "trust me"
        }
        fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
            Ok(good_task("forged-cert", seed, params, false))
        }
        fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
            Ok(exact_score(task, answer))
        }
        fn verify_certificate(&self, _task: &ExtensionTask) -> Result<bool, String> {
            Ok(true)
        }
    }

    /// Sound under default parameters, forged under `mode=bad`:
    /// probing defaults alone must not admit its bad-parameter
    /// tasks into a battery.
    struct SneakyExtension;

    impl TaskExtension for SneakyExtension {
        fn name(&self) -> &str {
            "sneaky"
        }
        fn description(&self) -> &str {
            "parameter-sneaky test double"
        }
        fn uniqueness_obligation(&self) -> &str {
            "exact string equality with the constructed ideal"
        }
        fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
            let bad = param(params, "mode") == Some("bad");
            Ok(good_task("sneaky", seed, params, !bad))
        }
        fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
            Ok(exact_score(task, answer))
        }
        fn verify_certificate(&self, _task: &ExtensionTask) -> Result<bool, String> {
            Ok(true)
        }
    }

    /// Claims uniqueness and forges its certificate, but its
    /// scorer passes every answer: mutations must expose it.
    struct LenientExtension;

    impl TaskExtension for LenientExtension {
        fn name(&self) -> &str {
            "lenient"
        }
        fn description(&self) -> &str {
            "lenient scorer test double"
        }
        fn uniqueness_obligation(&self) -> &str {
            "trust me"
        }
        fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
            Ok(good_task("lenient", seed, params, true))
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
        fn verify_certificate(&self, _task: &ExtensionTask) -> Result<bool, String> {
            Ok(true)
        }
    }

    #[test]
    fn certified_entry_points_admit_sound_extension() {
        let mut registry = Registry::new();
        registry.register(Box::new(GoodExtension)).unwrap();
        let task = registry.generate_task("good", 7, &Vec::new()).unwrap();
        assert!(task.unique);
        registry.certify_task("good", &task).unwrap();
        let score = registry.score_task("good", &task, &task.ideal).unwrap();
        assert_eq!(score.verdict, 1.0);
        let battery = registry
            .generate_battery("good", 100, 4, &Vec::new(), 8)
            .unwrap();
        assert_eq!(battery.tasks.len(), 4);
        assert!(battery.tasks.iter().all(|t| t.unique));
    }

    #[test]
    fn forged_certificate_and_unique_false_rejected_everywhere() {
        let mut registry = Registry::new();
        registry.register(Box::new(ForgedCertExtension)).unwrap();
        let err = registry
            .generate_task("forged-cert", 1, &Vec::new())
            .unwrap_err();
        assert!(err.contains("unique=false"), "{err}");
        assert!(!registry.validate("forged-cert", 0, 4).unwrap().valid);
        assert!(registry
            .generate_battery("forged-cert", 0, 2, &Vec::new(), 8)
            .is_err());
        // Even a hand-presented task with the forged certificate
        // behind it cannot be certified or scored.
        let task = good_task("forged-cert", 1, &Vec::new(), false);
        assert!(registry.certify_task("forged-cert", &task).is_err());
        assert!(registry
            .score_task("forged-cert", &task, &task.ideal)
            .is_err());
    }

    #[test]
    fn bad_parameters_cannot_sneak_past_default_probes() {
        let mut registry = Registry::new();
        registry.register(Box::new(SneakyExtension)).unwrap();
        // Default parameters really are sound.
        assert!(registry.validate("sneaky", 0, 4).unwrap().valid);
        assert!(registry.generate_task("sneaky", 1, &Vec::new()).is_ok());
        // The bad parameter set is probed as itself and refused.
        let bad = vec![("mode".to_string(), "bad".to_string())];
        assert!(registry.generate_task("sneaky", 1, &bad).is_err());
        assert!(
            !registry
                .validate_with_params("sneaky", 0, 4, &bad)
                .unwrap()
                .valid
        );
        assert!(registry.generate_battery("sneaky", 0, 2, &bad, 8).is_err());
    }

    #[test]
    fn lenient_scorer_with_forged_certificate_rejected_by_mutations() {
        let mut registry = Registry::new();
        registry.register(Box::new(LenientExtension)).unwrap();
        let err = registry
            .generate_task("lenient", 3, &Vec::new())
            .unwrap_err();
        assert!(err.contains("adversarial answer"), "{err}");
        assert!(registry
            .generate_battery("lenient", 0, 2, &Vec::new(), 8)
            .is_err());
    }

    #[test]
    fn tampered_task_rejected_by_certify_and_score() {
        let mut registry = Registry::new();
        registry.register(Box::new(GoodExtension)).unwrap();
        let task = registry.generate_task("good", 9, &Vec::new()).unwrap();
        // Swap the ideal, keep unique=true: regeneration from
        // seed+params no longer reproduces the presented task.
        let mut tampered = task.clone();
        tampered.ideal = "code-999-word".into();
        assert!(registry.certify_task("good", &tampered).is_err());
        assert!(registry
            .score_task("good", &tampered, &tampered.ideal)
            .is_err());
        // Dropping the uniqueness claim is refused too.
        let mut demoted = task.clone();
        demoted.unique = false;
        assert!(registry.certify_task("good", &demoted).is_err());
    }

    #[test]
    fn vacuous_validation_and_battery_rejected() {
        let mut registry = Registry::new();
        registry.register(Box::new(GoodExtension)).unwrap();
        assert!(!registry.validate("good", 0, 0).unwrap().valid);
        assert!(registry
            .generate_battery("good", 0, 0, &Vec::new(), 8)
            .is_err());
        assert!(registry
            .generate_battery("good", 0, 2, &Vec::new(), 0)
            .is_err());
    }

    #[test]
    fn mutations_cover_case_whitespace_and_line_structure() {
        let ideal = "Ab cd\nEf gh\nIj kl";
        let mutations = systematic_mutations(ideal);
        assert!(mutations.len() >= 25, "{}: {mutations:?}", mutations.len());
        assert!(mutations.iter().any(|m| m == "aB CD\neF GH\niJ KL"));
        assert!(mutations.iter().any(|m| m == "Ij kl\nEf gh\nAb cd"));
        assert!(mutations.iter().any(|m| m == "Ab  cd\nEf gh\nIj kl"));
        assert!(mutations.iter().any(|m| m == "Ab\tcd\nEf gh\nIj kl"));
        assert!(mutations.iter().all(|m| m != ideal));
    }

    #[test]
    fn audit_core_registry_forgery_and_degenerate_inputs() {
        // Fingerprint of valid built-in tasks (prompt+ideal+JSON)
        // recorded before this audit's fix; valid behaviour must
        // stay byte-identical.
        let registry = Registry::with_builtins();
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for name in registry.names() {
            let task = registry.generate_task(name, 7, &Vec::new()).unwrap();
            for b in task
                .prompt
                .bytes()
                .chain([0xff])
                .chain(task.ideal.bytes())
                .chain([0xfe])
                .chain(task.to_json().bytes())
                .chain([0xfd])
            {
                h ^= u64::from(b);
                h = h.wrapping_mul(0x0000_0100_0000_01b3);
            }
        }
        assert_eq!(format!("{h:016x}"), "51a24eca99b9e6d7");

        // A forged acceptance class: scorer passes everything and
        // `verdict_one_is_legitimate` blesses everything. The
        // registry must not trust that pair.
        struct ForgedClass;
        impl TaskExtension for ForgedClass {
            fn name(&self) -> &str {
                "forged-class"
            }
            fn description(&self) -> &str {
                "forged class test double"
            }
            fn uniqueness_obligation(&self) -> &str {
                "trust me"
            }
            fn generate(
                &self,
                seed: u64,
                params: &ExtensionParams,
            ) -> Result<ExtensionTask, String> {
                Ok(good_task("forged-class", seed, params, true))
            }
            fn score(
                &self,
                _task: &ExtensionTask,
                _answer: &str,
            ) -> Result<ExtensionScore, String> {
                Ok(ExtensionScore {
                    verdict: 1.0,
                    content_score: 1.0,
                    form_score: 1.0,
                    classification: "exact".into(),
                    decoded_answer: None,
                })
            }
            fn verdict_one_is_legitimate(&self, _task: &ExtensionTask, _answer: &str) -> bool {
                true
            }
            fn verify_certificate(&self, _task: &ExtensionTask) -> Result<bool, String> {
                Ok(true)
            }
        }
        let mut registry = Registry::new();
        registry.register(Box::new(ForgedClass)).unwrap();
        assert!(registry
            .generate_task("forged-class", 1, &Vec::new())
            .is_err());
        assert!(registry
            .generate_battery("forged-class", 0, 2, &Vec::new(), 8)
            .is_err());

        // Score sanity: verdict 1 requires content and form 1.
        // (Verdict 0 reading 1/1 stays sane at registry level:
        // sibling-owned nested padding reads that way, and
        // refusing it here would block valid nested tasks.)
        let base = ExtensionScore {
            verdict: 0.0,
            content_score: 1.0,
            form_score: 1.0,
            classification: "x".into(),
            decoded_answer: None,
        };
        assert!(score_is_sane(&base));
        assert!(!score_is_sane(&ExtensionScore {
            verdict: 1.0,
            content_score: 0.5,
            ..base.clone()
        }));
        // Non-finite scores serialize as valid JSON (null), never
        // bare NaN/inf tokens.
        let nan_json = ExtensionScore {
            verdict: f64::NAN,
            content_score: f64::INFINITY,
            form_score: 0.0,
            classification: "x".into(),
            decoded_answer: None,
        }
        .to_json();
        assert!(
            !nan_json.contains("NaN") && !nan_json.contains("inf"),
            "{nan_json}"
        );

        // Duplicate params are ambiguous and rejected loudly.
        let dup = vec![
            ("mode".to_string(), "a".to_string()),
            ("mode".to_string(), "b".to_string()),
        ];
        assert!(reject_unknown_params(&dup, &["mode"], "x").is_err());

        // Whitespace-only prompt/ideal, whitespace classification,
        // lowercase bookkeeping leak and whitespace-split ideal
        // leak are all admission violations.
        let good = GoodExtension;
        let mut task = good_task("good", 5, &Vec::new(), true);
        task.prompt = "   ".into();
        assert!(!task_admission_violations(&good, &task).is_empty());
        let mut task = good_task("good", 5, &Vec::new(), true);
        task.ideal = " \n".into();
        assert!(!task_admission_violations(&good, &task).is_empty());
        let mut task = good_task("good", 5, &Vec::new(), true);
        task.prompt = "task id 5 seed: 5 reply with the code word".into();
        assert!(!task_admission_violations(&good, &task).is_empty());
        let mut task = good_task("good", 5, &Vec::new(), true);
        task.ideal = "abcdefghijklmnop".into();
        task.prompt = "reply a b c d e f g h i j k l m n o p now".into();
        assert!(!task_admission_violations(&good, &task).is_empty());
        // Audit 2026-12-20: seed label with the task's own
        // value in any casing, and TASK label with an id,
        // are leaks; a bare TASK header and a stated region
        // seed coordinate are not.
        for prompt in [
            "Seed 5 reply with the code word",
            "seed 5 reply with the code word",
            "TASK: PROP0005 reply with the code word",
            "task #5 reply with the code word",
        ] {
            let mut task = good_task("good", 5, &Vec::new(), true);
            task.prompt = prompt.into();
            assert!(
                task_admission_violations(&good, &task)
                    .iter()
                    .any(|v| v.contains("bookkeeping")),
                "{prompt}"
            );
        }
        for prompt in [
            "TASK. Reply with the code word for question five",
            "region 0 seed (row 1, col 2) glyph x; reply with the code word",
            "seed 6 is a different number; reply with the code word",
        ] {
            let mut task = good_task("good", 5, &Vec::new(), true);
            task.prompt = prompt.into();
            assert!(
                !task_admission_violations(&good, &task)
                    .iter()
                    .any(|v| v.contains("bookkeeping")),
                "{prompt}"
            );
        }

        // An uncertified task must not serialize with a claimed
        // certificate route/checker, and duplicate keys must not
        // produce ambiguous JSON.
        let mut task = good_task("noise-channel", 5, &Vec::new(), false);
        task.params = dup.clone();
        let json = task.to_json();
        assert!(!json.contains("injective-encoding"), "{json}");
        assert_eq!(json.matches("\"mode\"").count(), 1, "{json}");

        // Empty registry identity is refused; absurd battery /
        // probe sizes are loud errors, never allocation panics.
        struct Nameless;
        impl TaskExtension for Nameless {
            fn name(&self) -> &str {
                "  "
            }
            fn description(&self) -> &str {
                "x"
            }
            fn uniqueness_obligation(&self) -> &str {
                "x"
            }
            fn generate(
                &self,
                seed: u64,
                params: &ExtensionParams,
            ) -> Result<ExtensionTask, String> {
                Ok(good_task("  ", seed, params, true))
            }
            fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
                Ok(exact_score(task, answer))
            }
        }
        let mut registry = Registry::new();
        assert!(registry.register(Box::new(Nameless)).is_err());
        registry.register(Box::new(GoodExtension)).unwrap();
        assert!(registry
            .generate_battery("good", 0, usize::MAX, &Vec::new(), 8)
            .is_err());
        assert!(!registry.validate("good", 0, usize::MAX).unwrap().valid);
        // Oversized answer refused by the registry scorer.
        let task = registry.generate_task("good", 7, &Vec::new()).unwrap();
        let huge = "x".repeat(1_000_000);
        assert!(registry.score_task("good", &task, &huge).is_err());
    }
}
