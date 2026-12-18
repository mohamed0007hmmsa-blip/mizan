//! Shared task model: the one model both engines agree on.
//! Faithful port of `engine/program.py`.
//!
//! A [`Task`] is a drawing + the general rules that make it + its
//! ideal solutions, generated together: `ideal` (the generator's
//! constructed witness), `description` (canonical minimal text),
//! `prompt` (full-precision text sent to a model), and `unique`
//! (whether the rule set admits exactly ONE drawing -- decided by
//! the uniqueness check, travels with the task, part of equality).
//!
//! A rule's parameters are a sorted list of `(key, value)` string
//! pairs in storage, so a rule has exactly one canonical spelling;
//! the text engine writes parameters in the kind's declaration
//! order ([`rule_param_order`]). Values carry no spaces. An
//! adjacency side is written `color:red` or `symbol:*`. A list
//! value is comma-separated, e.g. `red,blue,green`.

use crate::blocks::{is_valid_token, Drawing};
use crate::{json_str, py_repr_str};

/// General rule kinds (see `engine/program.py` module docstring for
/// each kind's meaning; semantics live in the `engine-rules` crate).
pub const RULE_KINDS: [&str; 11] = [
    "count",
    "percentage",
    "mixed",
    "equal_division",
    "adjacency_ban",
    "adjacency_require",
    "position",
    "symmetry",
    "tiling",
    "exclusion",
    "construction",
];

/// Shape families the drawing engine can generate. The family is a
/// parameter of generation, never a fixed list of tasks: any size
/// and any family may be requested, and `irregular` covers extreme
/// random irregular shapes.
pub const SHAPE_KINDS: [&str; 10] = [
    "rectangle_solid",
    "rectangle_hollow",
    "pyramid",
    "cross",
    "line",
    "l_shape",
    "ring",
    "irregular",
    "checker",
    "diagonal",
];

/// Required parameter keys per rule kind, in declaration order.
/// `op` is one of `==`, `>=`, `<=`. `direction` is `any`, `left`
/// or `right`. `axis` is `vertical`, `horizontal` or `both`.
fn rule_params_table(kind: &str) -> Option<&'static [&'static str]> {
    Some(match kind {
        "count" => &["target", "value", "n", "op"],
        "percentage" => &["target", "value", "p", "op"],
        "mixed" => &["target", "value1", "n1", "value2", "p2"],
        "equal_division" => &["target", "values", "each"],
        "adjacency_ban" => &["first", "second", "direction", "radius"],
        "adjacency_require" => &["first", "second", "direction", "radius"],
        "position" => &["x", "y", "color", "symbol"],
        "symmetry" => &["axis"],
        "tiling" => &["period_x", "period_y"],
        "exclusion" => &["x0", "y0", "x1", "y1"],
        "construction" => &["shape", "apex_x", "apex_y", "rows"],
        _ => return None,
    })
}

/// The canonical spelling order of a kind's parameters (the order
/// the text engine writes them in). Storage is sorted; spelling
/// follows this order. Panics on an unknown kind (Python raises).
pub fn rule_param_order(kind: &str) -> &'static [&'static str] {
    rule_params_table(kind).unwrap_or_else(|| panic!("unknown rule kind {}", py_repr_str(kind)))
}

/// Checked [`rule_params`]: Python `ValueError` becomes `Err` with
/// the same message.
pub fn try_rule_params(
    kind: &str,
    values: &[(&str, &str)],
) -> Result<Vec<(String, String)>, String> {
    let required = match rule_params_table(kind) {
        Some(r) => r,
        None => return Err(format!("unknown rule kind {}", py_repr_str(kind))),
    };
    let mut got: Vec<&str> = values.iter().map(|(k, _)| *k).collect();
    got.sort();
    let mut want: Vec<&str> = required.to_vec();
    want.sort();
    if got != want {
        return Err(format!(
            "rule kind {} needs exactly parameters {}, got {}",
            py_repr_str(kind),
            py_repr_tuple(required),
            py_repr_tuple(&got)
        ));
    }
    for (key, value) in values {
        if value.is_empty() || value.chars().any(|ch| ch.is_whitespace()) {
            return Err(format!(
                "rule parameter {key}={} is not a plain token",
                py_repr_str(value)
            ));
        }
    }
    let mut params: Vec<(String, String)> = values
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect();
    params.sort();
    Ok(params)
}

/// Build the canonical parameter list for a rule of `kind`. Keys are
/// stored sorted; exactly the required keys must be given, no more
/// and no fewer. Values are strings with no spaces. Panics
/// otherwise (Python raises `ValueError`).
pub fn rule_params(kind: &str, values: &[(&str, &str)]) -> Vec<(String, String)> {
    try_rule_params(kind, values).unwrap_or_else(|e| panic!("{e}"))
}

/// Python `repr()` of a tuple of strings: `('target', 'value')`,
/// with the one-element trailing comma `('axis',)`.
fn py_repr_tuple(items: &[&str]) -> String {
    let inner: Vec<String> = items.iter().map(|s| py_repr_str(s)).collect();
    if inner.len() == 1 {
        format!("({},)", inner[0])
    } else {
        format!("({})", inner.join(", "))
    }
}

/// The one canonical ordering of rules, used by the task model and
/// by both engines: by kind, then by parameters.
pub fn rule_sort_key(rule: &Rule) -> (String, Vec<(String, String)>) {
    (rule.kind.clone(), rule.params.clone())
}

/// One general, machine-checkable rule of a task. `params` is the
/// canonical sorted list built by [`rule_params`]. Two rules are
/// equal iff kind and params are equal, so a rule parsed back from
/// text is the same rule.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rule {
    /// Kind tag.
    pub kind: String,
    /// Rule parameters as sorted (key, value) pairs.
    pub params: Vec<(String, String)>,
}

impl Rule {
    /// Checked constructor mirroring Python `Rule.__post_init__`:
    /// known kind, exactly the required params, plain-token values;
    /// storage normalised to sorted order.
    pub fn try_new(kind: impl Into<String>, params: Vec<(String, String)>) -> Result<Rule, String> {
        let kind = kind.into();
        if !RULE_KINDS.contains(&kind.as_str()) {
            return Err(format!("unknown rule kind {}", py_repr_str(&kind)));
        }
        let pairs: Vec<(&str, &str)> = params
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        let expected = try_rule_params(&kind, &pairs)?;
        let mut sorted = params;
        sorted.sort();
        if expected != sorted {
            return Err(format!(
                "rule params are not canonical for kind {}",
                py_repr_str(&kind)
            ));
        }
        Ok(Rule {
            kind,
            params: sorted,
        })
    }

    /// Python `Rule(kind, params)`: panics when invalid.
    pub fn new(kind: impl Into<String>, params: Vec<(String, String)>) -> Rule {
        Self::try_new(kind, params).unwrap_or_else(|e| panic!("{e}"))
    }

    /// Convenience: build from `&[(&str, &str)]` via [`rule_params`],
    /// the way Python call sites write
    /// `Rule("count", rule_params("count", target=..., ...))`.
    pub fn from_pairs(kind: &str, values: &[(&str, &str)]) -> Rule {
        Rule::new(kind, rule_params(kind, values))
    }

    /// The value of one parameter. Panics if absent (Python raises
    /// `KeyError`).
    pub fn get(&self, key: &str) -> &str {
        self.get_opt(key).unwrap_or_else(|| {
            panic!(
                "rule {} has no parameter {}",
                py_repr_str(&self.kind),
                py_repr_str(key)
            )
        })
    }

    /// Optional value by key.
    pub fn get_opt(&self, key: &str) -> Option<&str> {
        self.params
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v.as_str())
    }

    /// Python `to_dict()` as a JSON string. Note Python's dict keeps
    /// params in sorted storage order; so does this.
    pub fn to_json(&self) -> String {
        let params: Vec<String> = self
            .params
            .iter()
            .map(|(k, v)| format!("{}: {}", json_str(k), json_str(v)))
            .collect();
        format!(
            "{{\"kind\": {}, \"params\": {{{}}}}}",
            json_str(&self.kind),
            params.join(", ")
        )
    }
}

/// One generated task: drawing + rules + ideal solutions.
///
/// `ideal` is the generator's own constructed witness drawing.
/// `description` is the canonical text (text engine) and `prompt`
/// the full-precision text sent to a model; both describe the same
/// task. `allowed_symbols` / `allowed_colors` are the alphabets the
/// task draws from. `symbol_mode` is `"constrained"` or
/// `"unconstrained"`. `seed` is the seed the task was generated
/// from; the same seed reproduces the same task.
///
/// `unique` records the engine's uniqueness verdict: true only when
/// the uniqueness check proved exactly one satisfying drawing (the
/// ideal). `uniqueness_method` / `uniqueness_detail` are provenance.
/// `position_rule_fraction` is the share of the rule set that is
/// per-cell `position` rules. `global_only_unique` is true when the
/// task stays unique even with every `position` rule removed.
///
/// Equality is about the task, not its provenance text: same id,
/// seed, size, shape, mode, alphabets, rules, ideal drawing and
/// uniqueness verdict. Description/prompt/method/detail/fraction/
/// global-only are excluded, exactly as in Python `Task.__eq__`.
#[derive(Clone, Debug)]
pub struct Task {
    /// Task id.
    pub task_id: String,
    /// Seed for the deterministic generator (same seed, same task).
    pub seed: u64,
    /// Grid width in cells.
    pub width: usize,
    /// Grid height in cells.
    pub height: usize,
    /// Shape kind tag.
    pub shape_kind: String,
    /// Symbol mode (constrained/unconstrained).
    pub symbol_mode: String,
    /// Allowed symbols.
    pub allowed_symbols: Vec<String>,
    /// Allowed colours.
    pub allowed_colors: Vec<String>,
    /// Rules.
    pub rules: Vec<Rule>,
    /// Ideal (reference) drawing.
    pub ideal: Drawing,
    /// Canonical description text.
    pub description: String,
    /// Prompt text sent to the model (never states the answer).
    pub prompt: String,
    /// Whether uniqueness was proven for this task.
    pub unique: bool,
    /// Uniqueness method tag.
    pub uniqueness_method: String,
    /// Uniqueness detail.
    pub uniqueness_detail: String,
    /// Position-rule fraction.
    pub position_rule_fraction: f64,
    /// Whether uniqueness holds only via global rules.
    pub global_only_unique: bool,
}

impl PartialEq for Task {
    fn eq(&self, other: &Self) -> bool {
        self.task_id == other.task_id
            && self.seed == other.seed
            && self.width == other.width
            && self.height == other.height
            && self.shape_kind == other.shape_kind
            && self.symbol_mode == other.symbol_mode
            && self.allowed_symbols == other.allowed_symbols
            && self.allowed_colors == other.allowed_colors
            && self.rules == other.rules
            && self.ideal == other.ideal
            && self.unique == other.unique
    }
}

impl Task {
    /// Checked constructor mirroring Python `Task.__post_init__`:
    /// rules sorted into canonical order, known shape/mode, positive
    /// size matching the ideal, non-empty ideal, valid alphabet
    /// tokens. Optional fields take Python's defaults.
    // Signature mirrors the Python original parameter-for-parameter;
    // grouping into a struct would diverge from the ported API.
    #[allow(clippy::too_many_arguments)]
    pub fn try_new(
        task_id: impl Into<String>,
        seed: u64,
        width: usize,
        height: usize,
        shape_kind: impl Into<String>,
        symbol_mode: impl Into<String>,
        allowed_symbols: Vec<String>,
        allowed_colors: Vec<String>,
        rules: Vec<Rule>,
        ideal: Drawing,
    ) -> Result<Task, String> {
        let shape_kind = shape_kind.into();
        let symbol_mode = symbol_mode.into();
        let mut rules = rules;
        rules.sort_by_key(rule_sort_key);
        if !SHAPE_KINDS.contains(&shape_kind.as_str()) {
            return Err(format!("unknown shape kind {}", py_repr_str(&shape_kind)));
        }
        if symbol_mode != "constrained" && symbol_mode != "unconstrained" {
            return Err(format!("unknown symbol mode {}", py_repr_str(&symbol_mode)));
        }
        if width == 0 || height == 0 {
            return Err(format!("grid size must be positive, got {width}x{height}"));
        }
        if ideal.width != width || ideal.height != height {
            return Err("ideal drawing does not match the task grid size".into());
        }
        if ideal.n_filled() < 1 {
            return Err("a task's ideal drawing must not be empty".into());
        }
        for token in allowed_symbols.iter().chain(allowed_colors.iter()) {
            if !is_valid_token(token) {
                return Err(format!("invalid alphabet token {}", py_repr_str(token)));
            }
        }
        Ok(Task {
            task_id: task_id.into(),
            seed,
            width,
            height,
            shape_kind,
            symbol_mode,
            allowed_symbols,
            allowed_colors,
            rules,
            ideal,
            description: String::new(),
            prompt: String::new(),
            unique: false,
            uniqueness_method: String::new(),
            uniqueness_detail: String::new(),
            position_rule_fraction: 0.0,
            global_only_unique: false,
        })
    }

    /// Python `Task(...)` with default optional fields: panics when
    /// invalid. Set `description`, `unique`, etc. on the returned
    /// value, as Python call sites pass them as keywords.
    // Signature mirrors the Python original parameter-for-parameter;
    // grouping into a struct would diverge from the ported API.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        task_id: impl Into<String>,
        seed: u64,
        width: usize,
        height: usize,
        shape_kind: impl Into<String>,
        symbol_mode: impl Into<String>,
        allowed_symbols: Vec<String>,
        allowed_colors: Vec<String>,
        rules: Vec<Rule>,
        ideal: Drawing,
    ) -> Task {
        Self::try_new(
            task_id,
            seed,
            width,
            height,
            shape_kind,
            symbol_mode,
            allowed_symbols,
            allowed_colors,
            rules,
            ideal,
        )
        .unwrap_or_else(|e| panic!("{e}"))
    }

    /// Number of rules.
    pub fn n_rules(&self) -> usize {
        self.rules.len()
    }

    /// The ideal drawing, under the name the verifier reads.
    pub fn ideal_drawing(&self) -> &Drawing {
        &self.ideal
    }

    /// The ideal text for the READ direction: the canonical
    /// description. Held by the engine, never shown to the model as
    /// a WRITE input.
    pub fn ideal_text(&self) -> &str {
        &self.description
    }

    /// The task's real symbol alphabet.
    pub fn alphabet(&self) -> &[String] {
        &self.allowed_symbols
    }

    /// The task's real colour alphabet.
    pub fn colors(&self) -> &[String] {
        &self.allowed_colors
    }

    /// Python `to_dict()` as a JSON string, same keys, same order.
    pub fn to_json(&self) -> String {
        let symbols: Vec<String> = self.allowed_symbols.iter().map(|s| json_str(s)).collect();
        let colors: Vec<String> = self.allowed_colors.iter().map(|s| json_str(s)).collect();
        let rules: Vec<String> = self.rules.iter().map(|r| r.to_json()).collect();
        format!(
            "{{\"task_id\": {}, \"seed\": {}, \"width\": {}, \"height\": {}, \
             \"shape_kind\": {}, \"symbol_mode\": {}, \
             \"allowed_symbols\": [{}], \"allowed_colors\": [{}], \
             \"rules\": [{}], \"ideal\": {}, \"description\": {}, \
             \"prompt\": {}, \"unique\": {}, \"uniqueness_method\": {}, \
             \"uniqueness_detail\": {}, \"position_rule_fraction\": {}, \
             \"global_only_unique\": {}}}",
            json_str(&self.task_id),
            self.seed,
            self.width,
            self.height,
            json_str(&self.shape_kind),
            json_str(&self.symbol_mode),
            symbols.join(", "),
            colors.join(", "),
            rules.join(", "),
            self.ideal.to_json(),
            json_str(&self.description),
            json_str(&self.prompt),
            self.unique,
            json_str(&self.uniqueness_method),
            json_str(&self.uniqueness_detail),
            self.position_rule_fraction,
            self.global_only_unique
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::blocks::Block;

    #[test]
    fn rule_params_validation() {
        assert_eq!(RULE_KINDS.len(), 11);
        assert_eq!(SHAPE_KINDS.len(), 10);
        assert_eq!(rule_param_order("count"), ["target", "value", "n", "op"]);
        let params = rule_params(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "2"),
                ("op", "=="),
            ],
        );
        // Storage is sorted.
        assert_eq!(
            params,
            vec![
                ("n".into(), "2".into()),
                ("op".into(), "==".into()),
                ("target".into(), "color".into()),
                ("value".into(), "red".into()),
            ]
        );
        assert!(try_rule_params("count", &[("target", "color")]).is_err());
        assert!(try_rule_params("nope", &[]).is_err());
        assert!(try_rule_params("symmetry", &[("axis", "vertical axis")]).is_err());
        let rule = Rule::from_pairs("symmetry", &[("axis", "vertical")]);
        assert_eq!(rule.get("axis"), "vertical");
        assert_eq!(
            rule.to_json(),
            "{\"kind\": \"symmetry\", \"params\": {\"axis\": \"vertical\"}}"
        );
    }

    #[test]
    fn task_canonical_order_and_equality() {
        let ideal = Drawing::from_cells(2, 1, [Block::new(0, 0, "red", "*")]);
        let mk = |description: &str| {
            let mut t = Task::new(
                "t1",
                7,
                2,
                1,
                "line",
                "constrained",
                vec!["*".into()],
                vec!["red".into()],
                vec![
                    Rule::from_pairs("symmetry", &[("axis", "vertical")]),
                    Rule::from_pairs(
                        "count",
                        &[
                            ("target", "color"),
                            ("value", "red"),
                            ("n", "1"),
                            ("op", "=="),
                        ],
                    ),
                ],
                ideal.clone(),
            );
            t.description = description.into();
            t
        };
        let a = mk("one");
        let b = mk("two");
        // Rules sorted by kind: count before symmetry.
        assert_eq!(a.rules[0].kind, "count");
        assert_eq!(a.rules[1].kind, "symmetry");
        // Description is derived text, excluded from equality.
        assert_eq!(a, b);
        assert_eq!(a.n_rules(), 2);
        assert!(Task::try_new(
            "t",
            0,
            2,
            1,
            "bogus",
            "constrained",
            vec!["*".into()],
            vec!["red".into()],
            vec![],
            ideal
        )
        .is_err());
    }
}
