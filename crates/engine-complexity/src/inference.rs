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

const RULE_FORMAT_HINT: &str = concat!(
    "Answer with one rule per line, in this exact form: ",
    "RULE count target=symbol value=* n=4 op==; ",
    "RULE percentage target=symbol value=# p=40 op==; ",
    "RULE mixed target=color value1=red n1=3 value2=blue p2=50; ",
    "RULE equal_division target=color values=red,blue each=4; ",
    "RULE adjacency_ban first=symbol:* second=symbol:# direction=any radius=1; ",
    "RULE adjacency_require first=symbol:# second=symbol:* direction=any radius=1; ",
    "RULE position x=1 y=2 color=red symbol=*; ",
    "RULE symmetry axis=vertical; ",
    "RULE tiling period_x=2 period_y=2; ",
    "RULE exclusion x0=0 y0=0 x1=1 y1=1; ",
    "RULE construction shape=pyramid apex_x=2 apex_y=0 rows=3. ",
    "Omit the parts a rule does not have."
);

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
    while text.ends_with('.') {
        text.pop();
    }
    for article in ["a ", "an ", "the "] {
        if let Some(rest) = text.strip_prefix(article) {
            text = rest.to_string();
            break;
        }
    }
    text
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
            self.result,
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
        let prompt = format!(
            "The drawing below was made by following ONE rule. \
             State the rule.\n\n{drawing_text}\n\n{RULE_FORMAT_HINT}"
        );
        return Ok(InferenceTask {
            kind: kind.to_string(),
            prompt,
            ideal_answer: describe_rule(rule),
            source_rule_ids: vec![describe_rule(rule)],
            aliases: Vec::new(),
        });
    }
    if kind == "resemblance" {
        let (label, aliases) = match shape_label_for(task) {
            Ok(pair) => pair,
            Err(e) => match explicit_label {
                Some((label, aliases)) if !label.trim().is_empty() => {
                    (label.to_string(), aliases.to_vec())
                }
                _ => return Err(e),
            },
        };
        let prompt = format!(
            "What does this shape resemble / what is it? \
             Answer with the shape name.\n\n{drawing_text}"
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
    let description = &task.description;
    if description.trim().is_empty() {
        return Err("task carries no description text: a general-rule item \
             needs the text the symbols/shapes appear in"
            .to_string());
    }
    let mut ideal_lines: Vec<String> = rules.iter().map(describe_rule).collect();
    ideal_lines.sort();
    let prompt = format!(
        "What is the GENERAL RULE behind the symbols/shapes in this \
         text? State every rule.\n\n{description}\n\n{RULE_FORMAT_HINT}"
    );
    Ok(InferenceTask {
        kind: kind.to_string(),
        prompt,
        ideal_answer: ideal_lines.join("\n"),
        source_rule_ids: rules.iter().map(describe_rule).collect(),
        aliases: Vec::new(),
    })
}

/// All inference items for one drawing task: one `rule` item
/// per generating rule, one `resemblance`, one `general_rule`.
pub fn make_inference_tasks(task: &Task) -> Result<Vec<InferenceTask>, String> {
    let mut items = Vec::new();
    for i in 0..task.rules.len() {
        items.push(make_inference_task(task, "rule", i as i64)?);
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
    let ideal_rule = parse_rule_text(ideal_answer).expect("ideal answer is a canonical rule line");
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
    let mut ideal_identities: Vec<String> = ideal_lines
        .iter()
        .map(|line| rule_identity(&parse_rule_text(line).expect("ideal answer is canonical")))
        .collect();
    ideal_identities.sort();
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
    let mut accepted: BTreeSet<String> = BTreeSet::new();
    accepted.insert(normalise_label(ideal_answer));
    for alias in aliases {
        accepted.insert(normalise_label(alias));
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
}
