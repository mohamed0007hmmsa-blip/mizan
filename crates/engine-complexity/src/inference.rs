//! Reverse-inference test family. Faithful port of
//! `engine/inference.py`.
//!
//! The model is GIVEN symbols/shapes and must INFER:
//! (a) `rule` -- what is the RULE that produced these?
//! (b) `resemblance` -- what does this shape RESEMBLE?
//! (c) `general_rule` -- what is the GENERAL RULE behind the
//!     symbols/shapes in a text?
//!
//! Each item carries its engine-owned ideal answer by
//! construction. Verification is strict and deterministic:
//! (a)/(c) answered in canonical rule text, parsed rules must
//! be exactly the ideal rules (any order for (c)); (b)
//! answered with the shape label, normalised form must equal
//! the ideal label or a registered alias. No partial credit.
//!
//! Python is duck-typed over task objects/dicts; the Rust port
//! takes the engine [`Task`] (shape label from
//! `task.shape_kind`, description from `task.description`),
//! plus explicit-label variants mirroring Python's fixture
//! fields (`shape_label` / `shape_aliases`).

use engine_core::program::Task;
use engine_rules::rules::{describe_rule, parse_rule_text, rule_identity};
use engine_verify::verify::{format_drawing, normalise_text};
use std::collections::BTreeSet;

/// Inference kinds.
pub const INFERENCE_KINDS: [&str; 3] = ["rule", "resemblance", "general_rule"];

/// Resemblance labels: shape_kind -> (label, aliases). The
/// label is the family the generator recorded -- never guessed
/// from the drawing.
pub const SHAPE_LABELS: [(&str, &str, &[&str]); 10] = [
    ("rectangle_solid", "rectangle", &["solid rectangle"]),
    (
        "rectangle_hollow",
        "hollow rectangle",
        &["rectangle outline", "rectangle frame"],
    ),
    ("pyramid", "pyramid", &[]),
    ("cross", "cross", &["plus", "plus sign"]),
    ("line", "line", &[]),
    ("l_shape", "L shape", &["L"]),
    ("ring", "ring", &[]),
    ("irregular", "irregular shape", &["irregular blob", "blob"]),
    ("checker", "checkerboard", &["checker pattern"]),
    ("diagonal", "diagonal", &["diagonal line"]),
];

/// One example per rule kind, with fallbacks. Examples are
/// chosen at issuance so no example equals an ideal rule of
/// this item: a concrete example that coincides with the
/// ideal (symmetry axis=vertical, tiling 2x2, ...) is a
/// copyable answer, not a format hint (2026-12-22 fortify
/// fuzz). The count/percentage examples also previously
/// taught `op==`, which does not parse: canonical text is
/// `op===` (the `=` separator plus the `==` operator).
const RULE_EXAMPLES: &[&[&str]] = &[
    &[
        "RULE count target=symbol value=* n=4 op===",
        "RULE count target=symbol value=* n=7 op===",
        "RULE count target=color value=red n=3 op=>=",
        "RULE count target=<target> value=<value> n=<n> op=<op>",
    ],
    &[
        "RULE percentage target=symbol value=# p=40 op===",
        "RULE percentage target=symbol value=# p=65 op===",
        "RULE percentage target=color value=blue p=25 op=<=",
        "RULE percentage target=<target> value=<value> p=<p> op=<op>",
    ],
    &[
        "RULE mixed target=color value1=red n1=3 value2=blue p2=50",
        "RULE mixed target=color value1=red n1=2 value2=blue p2=25",
        "RULE mixed target=symbol value1=* n1=5 value2=# p2=20",
        "RULE mixed target=<target> value1=<v1> n1=<n1> value2=<v2> p2=<p2>",
    ],
    &[
        "RULE equal_division target=color values=red,blue each=4",
        "RULE equal_division target=color values=red,blue each=3",
        "RULE equal_division target=symbol values=*,# each=2",
        "RULE equal_division target=<target> values=<v1,v2> each=<n>",
    ],
    &[
        "RULE adjacency_ban first=symbol:* second=symbol:# direction=any radius=1",
        "RULE adjacency_ban first=symbol:# second=symbol:* direction=any radius=1",
        "RULE adjacency_ban first=color:red second=color:blue direction=left radius=1",
        "RULE adjacency_ban first=<kind:value> second=<kind:value> direction=<dir> radius=<r>",
    ],
    &[
        "RULE adjacency_require first=symbol:# second=symbol:* direction=any radius=1",
        "RULE adjacency_require first=symbol:* second=symbol:# direction=any radius=1",
        "RULE adjacency_require first=color:blue second=color:red direction=right radius=1",
        "RULE adjacency_require first=<kind:value> second=<kind:value> direction=<dir> radius=<r>",
    ],
    &[
        "RULE position x=1 y=2 color=red symbol=*",
        "RULE position x=3 y=1 color=blue symbol=#",
        "RULE position x=0 y=4 color=green symbol=+",
        "RULE position x=<x> y=<y> color=<color> symbol=<symbol>",
    ],
    &[
        "RULE symmetry axis=vertical",
        "RULE symmetry axis=horizontal",
        "RULE symmetry axis=both",
        "RULE symmetry axis=<axis>",
    ],
    &[
        "RULE tiling period_x=2 period_y=2",
        "RULE tiling period_x=3 period_y=2",
        "RULE tiling period_x=2 period_y=3",
        "RULE tiling period_x=<px> period_y=<py>",
    ],
    &[
        "RULE exclusion x0=0 y0=0 x1=1 y1=1",
        "RULE exclusion x0=0 y0=0 x1=2 y1=1",
        "RULE exclusion x0=1 y0=1 x1=2 y1=2",
        "RULE exclusion x0=<x0> y0=<y0> x1=<x1> y1=<y1>",
    ],
    &[
        "RULE construction shape=pyramid apex_x=2 apex_y=0 rows=3",
        "RULE construction shape=pyramid apex_x=3 apex_y=0 rows=4",
        "RULE construction shape=pyramid apex_x=1 apex_y=0 rows=2",
        "RULE construction shape=<shape> apex_x=<x> apex_y=<y> rows=<n>",
    ],
];

/// Format hint whose concrete examples never equal any of
/// `ideals` (the placeholder fallback cannot equal a
/// canonical rule). Every concrete example parses as a
/// canonical rule; pinned by test.
fn rule_format_hint(ideals: &[String]) -> String {
    let examples: Vec<&str> = RULE_EXAMPLES
        .iter()
        .map(|variants| {
            variants
                .iter()
                .copied()
                .find(|ex| !ideals.iter().any(|ideal| ideal == ex))
                .unwrap_or(variants[variants.len() - 1])
        })
        .collect();
    format!(
        "Answer with one rule per line, in this exact form: {}. \
         Omit the parts a rule does not have. \
         Value domains: op is one of ==, >=, <=; target is color \
         or symbol; axis is vertical, horizontal or both; \
         direction is any, left or right; adjacency first/second \
         are color:<name> or symbol:<symbol>; construction shape \
         is pyramid. Coordinates: x counts columns from 0 at the \
         left and y counts rows from 0 at the top.",
        examples.join("; ")
    )
}

/// Legend for the drawing text embedded in rule/resemblance
/// prompts (`format_drawing` rows: comma-joined `color=symbol`
/// filled cells and `.` empty cells). Previously unstated, so
/// the symbol meanings and coordinate convention had to be
/// guessed (2026-12-20 prompt audit).
const DRAWING_LEGEND: &str = "The drawing is given row by row, \
    top to bottom. Each row lists its cells left to right, \
    separated by commas: 'color=symbol' for a filled cell and \
    '.' for an empty cell. Coordinates: x counts columns from \
    0 at the left and y counts rows from 0 at the top.";

/// Normalise a resemblance label: lower case, strip, collapse
/// whitespace, drop a trailing full stop, drop a leading
/// article ("a" / "an" / "the").
pub fn normalise_label(text: &str) -> String {
    let mut text = text
        .trim()
        .to_lowercase()
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    // Iterate to a fixed point: stripping a trailing full
    // stop can expose a trailing space ("cross ." -> "cross ")
    // and stripping one article can expose another
    // ("the the cross"). The single pass was not idempotent
    // and scored "the cross ." 0 (2026-12-22 fortify fuzz:
    // 1793/20000 generated labels). Each iteration that
    // changes the text shortens it, so this terminates, and
    // the result is idempotent by construction.
    loop {
        let before = text.clone();
        while text.ends_with('.') {
            text.pop();
        }
        text = text.trim_end().to_string();
        for article in ["a ", "an ", "the "] {
            if let Some(rest) = text.strip_prefix(article) {
                text = rest.to_string();
                break;
            }
        }
        // An article alone ("the.", "a the .") is no label.
        if ["a", "an", "the"].contains(&text.as_str()) {
            text = String::new();
        }
        text = text.trim().to_string();
        if text == before {
            return text;
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
/// Inference task record (see the module documentation).
pub struct InferenceTask {
    /// Kind tag.
    pub kind: String,
    /// Prompt text sent to the model (never states the answer).
    pub prompt: String,
    /// Ideal answer.
    pub ideal_answer: String,
    /// Source rule ids.
    pub source_rule_ids: Vec<String>,
    /// Aliases.
    pub aliases: Vec<String>,
}

impl InferenceTask {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let ids: Vec<String> = self
            .source_rule_ids
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        let aliases: Vec<String> = self
            .aliases
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        format!(
            "{{\"kind\": {}, \"prompt\": {}, \"ideal_answer\": {}, \
             \"source_rule_ids\": [{}], \"aliases\": [{}]}}",
            engine_core::json_str(&self.kind),
            engine_core::json_str(&self.prompt),
            engine_core::json_str(&self.ideal_answer),
            ids.join(", "),
            aliases.join(", ")
        )
    }
}

#[derive(Clone, Debug, PartialEq)]
/// Inference result record (see the module documentation).
pub struct InferenceResult {
    /// Result record.
    pub result: f64,
    /// Whether the answer is correct.
    pub correct: bool,
    /// Issues found.
    pub issues: Vec<String>,
}

impl InferenceResult {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let issues: Vec<String> = self
            .issues
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        format!(
            "{{\"result\": {}, \"correct\": {}, \"issues\": [{}]}}",
            if self.result.is_finite() {
                format!("{}", self.result)
            } else {
                "null".to_string()
            },
            self.correct,
            issues.join(", ")
        )
    }
}

fn shape_label_for(task: &Task) -> Result<(String, Vec<String>), String> {
    for (kind, label, aliases) in SHAPE_LABELS {
        if task.shape_kind == kind {
            return Ok((
                label.to_string(),
                aliases.iter().map(|a| a.to_string()).collect(),
            ));
        }
    }
    Err("task carries no shape label: a resemblance item needs \
         the generator's recorded shape family or an explicit label"
        .to_string())
}

/// Build one reverse-inference item from a drawing task.
/// `rule_index` is used by kind `rule` only. For the
/// explicit-label fixture path use
/// [`make_inference_task_with_label`].
pub fn make_inference_task(
    task: &Task,
    kind: &str,
    rule_index: i64,
) -> Result<InferenceTask, String> {
    make_inference_task_inner(task, kind, rule_index, None)
}

/// As [`make_inference_task`], with an explicit resemblance
/// label + aliases (Python's `shape_label`/`shape_aliases`
/// fixture fields; used when the task carries no known
/// `shape_kind`).
pub fn make_inference_task_with_label(
    task: &Task,
    kind: &str,
    rule_index: i64,
    shape_label: &str,
    shape_aliases: &[String],
) -> Result<InferenceTask, String> {
    make_inference_task_inner(task, kind, rule_index, Some((shape_label, shape_aliases)))
}

fn make_inference_task_inner(
    task: &Task,
    kind: &str,
    rule_index: i64,
    explicit_label: Option<(&str, &[String])>,
) -> Result<InferenceTask, String> {
    if !INFERENCE_KINDS.contains(&kind) {
        return Err(format!(
            "unknown inference kind {}; expected one of ('rule', 'resemblance', 'general_rule')",
            engine_core::py_repr_str(kind)
        ));
    }
    let rules = &task.rules;
    let drawing_text = format_drawing(&task.ideal).join("\n");
    if kind == "rule" {
        if rule_index < 0 || rule_index as usize >= rules.len() {
            return Err(format!(
                "rule_index {rule_index} out of range for {} rules",
                rules.len()
            ));
        }
        let rule = &rules[rule_index as usize];
        // The drawing was generated under the task's whole rule
        // set; claiming ONE rule was literally false whenever
        // the task carried more (308 of 308 sampled rule items,
        // 2026-12-20 audit). Which generating rule is asked for
        // remains identifiable only from the drawing itself --
        // that underdetermination is the reverse-inference
        // measurement, stated as a limit in the research note.
        let ideal = describe_rule(rule);
        let hint = rule_format_hint(std::slice::from_ref(&ideal));
        let prompt = format!(
            "The drawing below was made by following a set of \
             rules. State the one generating rule this item asks \
             for.\n\n{DRAWING_LEGEND}\n\n{drawing_text}\n\n{hint}"
        );
        return Ok(InferenceTask {
            kind: kind.to_string(),
            prompt,
            ideal_answer: ideal.clone(),
            source_rule_ids: vec![ideal],
            aliases: Vec::new(),
        });
    }
    if kind == "resemblance" {
        // An explicit label wins over the recorded shape_kind:
        // silently ignoring a caller-supplied label minted an
        // item whose ideal was not the label asked for
        // (2026-12-22 fortify fuzz). Empty explicit label
        // falls back to the recorded family.
        let (label, aliases) = match explicit_label {
            Some((label, aliases)) if !label.trim().is_empty() => {
                (label.trim().to_string(), aliases.to_vec())
            }
            _ => shape_label_for(task)?,
        };
        let prompt = format!(
            "What does this shape resemble / what is it? \
             Answer with the shape name.\n\n{DRAWING_LEGEND}\n\n{drawing_text}"
        );
        return Ok(InferenceTask {
            kind: kind.to_string(),
            prompt,
            ideal_answer: label,
            source_rule_ids: rules.iter().map(describe_rule).collect(),
            aliases,
        });
    }
    // kind == "general_rule"
    if rules.is_empty() {
        // No generating rule to state: the ideal would be empty
        // and an empty answer scored 1.0 vacuously
        // (2026-12-20 audit).
        return Err("task carries no rules: a general-rule item needs              at least one generating rule"
            .to_string());
    }
    let description = &task.description;
    if description.trim().is_empty() {
        return Err("task carries no description text: a general-rule item \
             needs the text the symbols/shapes appear in"
            .to_string());
    }
    let mut ideal_lines: Vec<String> = rules.iter().map(describe_rule).collect();
    ideal_lines.sort();
    // A duplicated generating rule is one rule to state, not
    // two: the multiset ideal scored stating it once 0 with a
    // "duplicated" issue naming the wrong side
    // (2026-12-22 fortify fuzz).
    ideal_lines.dedup();
    // TASK/SEED are engine-private bookkeeping and must never
    // reach the model; a canonical description carries them as
    // its first lines (60 of 60 sampled general-rule prompts,
    // 2026-12-20 audit). A canonical description ALSO carries
    // every generating rule as a verbatim `RULE ...` line, so
    // the unstripped prompt contained the whole ideal answer
    // and the item measured copying, not inference
    // (2026-12-22 fortify fuzz). Strip TASK/SEED lines, every
    // `RULE ` line, and any line containing an ideal line;
    // the remaining text (SIZE/SHAPE/ROW/...) is the evidence.
    let stripped = engine_text::textgen::strip_task_seed_lines(description);
    let kept: Vec<&str> = stripped
        .lines()
        .filter(|line| {
            let t = line.trim();
            !t.starts_with("RULE ")
                && !ideal_lines
                    .iter()
                    .any(|ideal| line.contains(ideal.as_str()))
        })
        .collect();
    if kept.iter().all(|line| line.trim().is_empty()) {
        return Err(
            "task description carries no evidence text once TASK/SEED/RULE \
             lines are stripped: a general-rule item needs the text the \
             symbols/shapes appear in"
                .to_string(),
        );
    }
    let description = kept.join("\n") + "\n";
    let hint = rule_format_hint(&ideal_lines);
    let prompt = format!(
        "What is the GENERAL RULE behind the symbols/shapes in this \
         text? State every rule.\n\n{description}\n{hint}"
    );
    Ok(InferenceTask {
        kind: kind.to_string(),
        prompt,
        ideal_answer: ideal_lines.join("\n"),
        source_rule_ids: ideal_lines,
        aliases: Vec::new(),
    })
}

/// All inference items for one drawing task: one `rule` item
/// per generating rule, one `resemblance`, one `general_rule`.
pub fn make_inference_tasks(task: &Task) -> Result<Vec<InferenceTask>, String> {
    let mut items = Vec::new();
    for i in 0..task.rules.len() {
        let item = make_inference_task(task, "rule", i as i64)?;
        // Duplicated generating rules mint one item, not two
        // identical items double-counted in a battery.
        if !items
            .iter()
            .any(|prev: &InferenceTask| prev.ideal_answer == item.ideal_answer)
        {
            items.push(item);
        }
    }
    items.push(make_inference_task(task, "resemblance", 0)?);
    items.push(make_inference_task(task, "general_rule", 0)?);
    Ok(items)
}

// ---------------------------------------------------------------------------
// Verification
// ---------------------------------------------------------------------------

fn answer_lines(model_answer: &str) -> Vec<String> {
    let text = normalise_text(model_answer);
    text.split('\n')
        .filter(|line| !line.trim().is_empty())
        .map(|line| line.to_string())
        .collect()
}

fn verify_rule_answer(ideal_answer: &str, model_answer: &str) -> InferenceResult {
    let lines = answer_lines(model_answer);
    if lines.len() != 1 {
        return InferenceResult {
            result: 0.0,
            correct: false,
            issues: vec![format!(
                "expected exactly one rule line, got {}",
                lines.len()
            )],
        };
    }
    let model_rule = match parse_rule_text(&lines[0]) {
        Ok(rule) => rule,
        Err(exc) => {
            return InferenceResult {
                result: 0.0,
                correct: false,
                issues: vec![format!("answer does not parse as a rule: {exc}")],
            }
        }
    };
    // A corrupt/empty ideal is an engine-side defect, never a
    // model win and never a panic (2026-12-20 audit).
    let ideal_rule = match parse_rule_text(ideal_answer) {
        Ok(rule) => rule,
        Err(exc) => {
            return InferenceResult {
                result: 0.0,
                correct: false,
                issues: vec![format!("ideal answer is not a canonical rule: {exc}")],
            }
        }
    };
    if rule_identity(&model_rule) == rule_identity(&ideal_rule) {
        return InferenceResult {
            result: 1.0,
            correct: true,
            issues: Vec::new(),
        };
    }
    InferenceResult {
        result: 0.0,
        correct: false,
        issues: vec![format!(
            "stated rule {} is not the ideal rule {}",
            engine_core::py_repr_str(&lines[0]),
            engine_core::py_repr_str(ideal_answer)
        )],
    }
}

fn verify_general_rule_answer(ideal_answer: &str, model_answer: &str) -> InferenceResult {
    let lines = answer_lines(model_answer);
    let ideal_lines: Vec<&str> = ideal_answer
        .split('\n')
        .filter(|line| !line.trim().is_empty())
        .collect();
    let mut issues: Vec<String> = Vec::new();
    let mut model_identities: Vec<String> = Vec::new();
    for line in &lines {
        match parse_rule_text(line) {
            Ok(rule) => model_identities.push(rule_identity(&rule)),
            Err(exc) => issues.push(format!(
                "line does not parse as a rule: {} ({exc})",
                engine_core::py_repr_str(line)
            )),
        }
    }
    if ideal_lines.is_empty() {
        return InferenceResult {
            result: 0.0,
            correct: false,
            issues: vec!["ideal answer is empty: no rule to state".to_string()],
        };
    }
    let mut ideal_identities: Vec<String> = Vec::new();
    for line in &ideal_lines {
        match parse_rule_text(line) {
            Ok(rule) => ideal_identities.push(rule_identity(&rule)),
            Err(exc) => {
                return InferenceResult {
                    result: 0.0,
                    correct: false,
                    issues: vec![format!(
                        "ideal answer is not canonical: {} ({exc})",
                        engine_core::py_repr_str(line)
                    )],
                }
            }
        }
    }
    ideal_identities.sort();
    // Same dedup as issuance: a duplicated ideal line is one
    // rule to state (hand-built items included).
    ideal_identities.dedup();
    let mut sorted_model = model_identities.clone();
    sorted_model.sort();
    if sorted_model == ideal_identities && issues.is_empty() {
        return InferenceResult {
            result: 1.0,
            correct: true,
            issues: Vec::new(),
        };
    }
    if sorted_model != ideal_identities {
        let model_set: BTreeSet<&String> = model_identities.iter().collect();
        let ideal_set: BTreeSet<&String> = ideal_identities.iter().collect();
        let missing: Vec<&String> = ideal_set.difference(&model_set).copied().collect();
        let extra: Vec<&String> = model_set.difference(&ideal_set).copied().collect();
        if !missing.is_empty() {
            issues.push(format!(
                "missing rule(s): {}",
                engine_core::py_repr_str_list(
                    &missing.iter().map(|s| (*s).clone()).collect::<Vec<_>>()
                )
            ));
        }
        if !extra.is_empty() {
            issues.push(format!(
                "extra rule(s): {}",
                engine_core::py_repr_str_list(
                    &extra.iter().map(|s| (*s).clone()).collect::<Vec<_>>()
                )
            ));
        }
        // Duplicated lines already scored 0 (multiset compare)
        // but named no issue; count them explicitly.
        if missing.is_empty() && extra.is_empty() {
            issues.push(format!(
                "duplicated rule line(s): {} line(s) for {} ideal rule(s)",
                lines.len(),
                ideal_identities.len()
            ));
        }
    }
    InferenceResult {
        result: 0.0,
        correct: false,
        issues,
    }
}

fn verify_resemblance_answer(
    ideal_answer: &str,
    aliases: &[String],
    model_answer: &str,
) -> InferenceResult {
    let text = normalise_text(model_answer);
    let answer = normalise_label(&text);
    if normalise_label(ideal_answer).is_empty() {
        // Empty ideal + empty answer previously scored 1.0.
        return InferenceResult {
            result: 0.0,
            correct: false,
            issues: vec!["ideal answer is empty: no label to state".to_string()],
        };
    }
    let mut accepted: BTreeSet<String> = BTreeSet::new();
    accepted.insert(normalise_label(ideal_answer));
    for alias in aliases {
        let alias = normalise_label(alias);
        if !alias.is_empty() {
            accepted.insert(alias);
        }
    }
    if accepted.contains(&answer) {
        return InferenceResult {
            result: 1.0,
            correct: true,
            issues: Vec::new(),
        };
    }
    let accepted_list: Vec<String> = accepted.into_iter().collect();
    InferenceResult {
        result: 0.0,
        correct: false,
        issues: vec![format!(
            "answer {} is not the ideal label {} (accepted: {})",
            engine_core::py_repr_str(&text),
            engine_core::py_repr_str(ideal_answer),
            engine_core::py_repr_str_list(&accepted_list)
        )],
    }
}

/// Verify one inference answer against its engine-owned ideal
/// answer. Strict and deterministic: 1.0 for an exact ideal
/// match, 0.0 otherwise. (Python also accepts a list of lines;
/// join them with "\n" -- or " " for resemblance -- first, as
/// Python does.)
pub fn verify_inference(
    item: &InferenceTask,
    model_answer: &str,
) -> Result<InferenceResult, String> {
    match item.kind.as_str() {
        "rule" => Ok(verify_rule_answer(&item.ideal_answer, model_answer)),
        "general_rule" => Ok(verify_general_rule_answer(&item.ideal_answer, model_answer)),
        "resemblance" => Ok(verify_resemblance_answer(
            &item.ideal_answer,
            &item.aliases,
            model_answer,
        )),
        other => Err(format!(
            "unknown inference kind {}",
            engine_core::py_repr_str(other)
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_core::blocks::{Block, Drawing};
    use engine_core::program::Rule;

    fn fixture_task() -> Task {
        let ideal = Drawing::from_cells(
            3,
            3,
            [
                Block::new(1, 0, "red", "*"),
                Block::new(0, 1, "red", "*"),
                Block::new(1, 1, "red", "*"),
                Block::new(2, 1, "red", "*"),
                Block::new(1, 2, "red", "*"),
            ],
        );
        let mut task = Task::new(
            "fix-1",
            0,
            3,
            3,
            "cross",
            "constrained",
            vec!["*".to_string()],
            vec!["red".to_string()],
            vec![
                Rule::from_pairs(
                    "count",
                    &[
                        ("target", "symbol"),
                        ("value", "*"),
                        ("n", "5"),
                        ("op", "=="),
                    ],
                ),
                Rule::from_pairs("symmetry", &[("axis", "vertical")]),
            ],
            ideal,
        );
        task.description = engine_text::textgen::describe(&task);
        task
    }

    #[test]
    fn all_three_kinds_and_ideal_scores_one() {
        let task = fixture_task();
        let items = make_inference_tasks(&task).unwrap();
        assert_eq!(items.len(), 4); // 2 rules + resemblance + general
        for item in &items {
            let result = verify_inference(item, &item.ideal_answer).unwrap();
            assert_eq!(result.result, 1.0, "{}", item.kind);
            assert!(result.correct);
        }
        // Alias accepted, article/case/full-stop normalised.
        let resemblance = &items[2];
        assert_eq!(resemblance.ideal_answer, "cross");
        assert_eq!(
            verify_inference(resemblance, "The Plus Sign.")
                .unwrap()
                .result,
            1.0
        );
        assert_eq!(
            verify_inference(resemblance, "pyramid").unwrap().result,
            0.0
        );
    }

    #[test]
    fn wrong_and_missing_rules_score_zero() {
        let task = fixture_task();
        let general = make_inference_task(&task, "general_rule", 0).unwrap();
        // Reordered ideal still scores 1.
        let mut lines: Vec<&str> = general.ideal_answer.split('\n').collect();
        lines.reverse();
        assert_eq!(
            verify_inference(&general, &lines.join("\n"))
                .unwrap()
                .result,
            1.0
        );
        // Missing one rule scores 0 with the missing rule named.
        let result = verify_inference(&general, lines[0]).unwrap();
        assert_eq!(result.result, 0.0);
        assert!(result.issues.iter().any(|i| i.contains("missing")));
        // Unknown kind rejected.
        assert!(make_inference_task(&task, "bogus", 0).is_err());
        assert_eq!(
            normalise_label("  A  Hollow   Rectangle. "),
            "hollow rectangle"
        );
    }

    #[test]
    fn prompt_wording_legend_domains_and_no_task_seed() {
        // 2026-12-20 prompt audit: no false ONE-rule claim,
        // drawing legend + coordinate/value domains stated,
        // and TASK/SEED bookkeeping never reaches the model.
        let task = fixture_task();
        assert!(task.description.contains("TASK "));
        for item in make_inference_tasks(&task).unwrap() {
            assert!(!item.prompt.contains("following ONE rule"), "{}", item.kind);
            assert!(!item.prompt.contains("\nTASK "), "{}", item.kind);
            assert!(!item.prompt.contains("\nSEED "), "{}", item.kind);
            if item.kind != "general_rule" {
                assert!(item.prompt.contains("empty cell"), "{}", item.kind);
                assert!(item.prompt.contains("x counts columns"), "{}", item.kind);
            } else {
                assert!(item.prompt.contains("op is one of"), "{}", item.kind);
            }
        }
    }
    #[test]
    fn extra_unknown_duplicated_content_scores_zero() {
        // 2026-12-20 audit probe: all four fixture items
        // already scored extra junk/unknown/duplicated content
        // 0; pinned here so it stays counted.
        let task = fixture_task();
        for item in make_inference_tasks(&task).unwrap() {
            assert_eq!(
                verify_inference(&item, &item.ideal_answer).unwrap().result,
                1.0
            );
            for variant in [
                format!("{}\n€€€", item.ideal_answer),
                format!("{0}\n{0}", item.ideal_answer),
                format!("{} €€€ junk", item.ideal_answer.lines().next().unwrap()),
                String::new(),
            ] {
                assert_eq!(
                    verify_inference(&item, &variant).unwrap().result,
                    0.0,
                    "{} {variant:?}",
                    item.kind
                );
            }
        }
        // Duplicated general-rule line names the duplication.
        let general = make_inference_task(&task, "general_rule", 0).unwrap();
        let dup = format!("{0}\n{0}", general.ideal_answer.lines().next().unwrap());
        let result = verify_inference(&general, &dup).unwrap();
        assert_eq!(result.result, 0.0);
    }

    #[test]
    fn empty_or_corrupt_ideal_never_wins_or_panics() {
        // Before the fix: empty general/resemblance ideal +
        // empty answer scored 1.0, and a non-canonical ideal
        // panicked in verify (expect on parse).
        for (kind, ideal, answer) in [
            ("general_rule", "", ""),
            ("general_rule", "", "€€€"),
            ("resemblance", "", ""),
            ("rule", "not a rule", "RULE symmetry axis=vertical"),
            ("general_rule", "not a rule", "RULE symmetry axis=vertical"),
            ("rule", "", ""),
        ] {
            let item = InferenceTask {
                kind: kind.to_string(),
                prompt: String::new(),
                ideal_answer: ideal.to_string(),
                source_rule_ids: Vec::new(),
                aliases: vec![String::new()],
            };
            let result = verify_inference(&item, answer).unwrap();
            assert_eq!(result.result, 0.0, "{kind} {ideal:?}");
            assert!(!result.issues.is_empty(), "{kind} {ideal:?}");
        }
        // A task with no rules cannot mint a general-rule item.
        let mut task = fixture_task();
        task.rules = Vec::new();
        task.description = engine_text::textgen::describe(&task);
        assert!(make_inference_task(&task, "general_rule", 0).is_err());
        assert!(make_inference_tasks(&task).is_err());
    }

    #[test]
    fn prompt_ideal_fingerprint_20261222_fortify() {
        // Fingerprint intentionally changed 2026-12-22: general
        // prompt no longer leaks RULE lines, hint examples parse
        // and never equal the ideal. Was 0x013c31c0a15234e6.
        let mut parts: Vec<String> = Vec::new();
        for item in make_inference_tasks(&fixture_task()).unwrap() {
            parts.push(item.prompt);
            parts.push(item.ideal_answer);
        }
        let h = engine_core::fnv1a_of(parts.iter().flat_map(|s| s.bytes().chain([0xff])));
        assert_eq!(h, 0xaa6c_5a67_7f9a_f38f);
    }

    #[test]
    fn fortify_20261222_no_leak_parseable_hint_normalise_dedup() {
        let task = fixture_task();
        // General prompt: no ideal line, evidence retained.
        let general = make_inference_task(&task, "general_rule", 0).unwrap();
        for line in general.ideal_answer.lines() {
            assert!(!general.prompt.contains(line), "leak {line}");
        }
        assert!(general.prompt.contains("ROW ") || general.prompt.contains("SIZE "));
        // Every concrete hint example parses; placeholder is last.
        for variants in RULE_EXAMPLES {
            for ex in &variants[..variants.len() - 1] {
                assert!(parse_rule_text(ex).is_ok(), "example {ex}");
            }
            assert!(variants[variants.len() - 1].contains('<'));
            // Hint never contains an ideal equal to any variant.
            for ex in variants.iter() {
                let hint = rule_format_hint(&[ex.to_string()]);
                assert!(!hint.contains(ex), "hint leaks {ex}");
            }
        }
        // Normalise fixed point on the fuzz counterexamples.
        for v in [
            "cross .",
            "the cross .",
            "cross. .",
            "the the cross",
            "a an cross",
        ] {
            assert_eq!(normalise_label(v), "cross", "{v:?}");
            assert_eq!(normalise_label(&normalise_label(v)), "cross");
        }
        // Explicit label wins over recorded shape_kind.
        let item = make_inference_task_with_label(
            &task,
            "resemblance",
            0,
            " pyramid ",
            &["triangle".to_string()],
        )
        .unwrap();
        assert_eq!(item.ideal_answer, "pyramid");
        // Duplicated generating rule: one item, stated once = 1.
        let mut dup = fixture_task();
        dup.rules = vec![dup.rules[1].clone(), dup.rules[1].clone()];
        dup.description = engine_text::textgen::describe(&dup);
        assert_eq!(make_inference_tasks(&dup).unwrap().len(), 3);
        let g = make_inference_task(&dup, "general_rule", 0).unwrap();
        assert_eq!(g.ideal_answer.lines().count(), 1);
        assert_eq!(verify_inference(&g, &g.ideal_answer).unwrap().result, 1.0);
    }

    use engine_core::json_has_bare_nonfinite_token as bare_nonfinite_20261220;

    #[test]
    fn valid_output_fingerprint_20261220() {
        let s = format!(
            "{}{}",
            InferenceTask {
                kind: "rule".into(),
                prompt: "p".into(),
                ideal_answer: "a".into(),
                source_rule_ids: vec!["r1".into()],
                aliases: vec!["b".into()]
            }
            .to_json(),
            InferenceResult {
                result: 0.5,
                correct: false,
                issues: vec!["x".into()]
            }
            .to_json()
        );
        assert_eq!(
            (s.len(), engine_core::fnv1a(&s)),
            (147, 13357090251053711667),
            "{s}"
        );
    }
    #[test]
    fn nonfinite_json_renders_null_20261220() {
        for v in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            let s = InferenceResult {
                result: v,
                correct: false,
                issues: vec![],
            }
            .to_json();
            assert!(!bare_nonfinite_20261220(&s), "{s}");
            assert!(s.contains("\"result\": null"), "{s}");
        }
    }
}
