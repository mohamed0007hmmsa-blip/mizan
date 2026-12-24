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
use crate::{json_f64, json_str, py_repr_str, py_repr_tuple};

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

/// Checked [`rule_param_order`]: an unknown kind is a clean
/// `Err` (same message), never a panic.
pub fn try_rule_param_order(kind: &str) -> Result<&'static [&'static str], String> {
    rule_params_table(kind).ok_or_else(|| format!("unknown rule kind {}", py_repr_str(kind)))
}

/// The canonical spelling order of a kind's parameters (the order
/// the text engine writes them in). Storage is sorted; spelling
/// follows this order. Panics on an unknown kind (Python raises);
/// use [`try_rule_param_order`] for untrusted kind tags.
pub fn rule_param_order(kind: &str) -> &'static [&'static str] {
    try_rule_param_order(kind).unwrap_or_else(|e| panic!("{e}"))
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
        // Plain token: no whitespace, no canonical-text
        // delimiters that no legitimate value carries (`|` and
        // `;` separate description fields / sentences), and no
        // control characters. Context delimiters that ARE part
        // of values stay legal here (`,` in equal-division
        // lists, `:` in adjacency sides, `=` in comparison ops);
        // the rules crate validates those per kind.
        if value.is_empty()
            || value
                .chars()
                .any(|ch| ch.is_whitespace() || ch.is_control() || ch == '|' || ch == ';')
        {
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
        // Original composition kept (no new panic site): the
        // two halves are the existing fail-loud wrappers, in
        // the same order with the same messages as
        // `try_from_pairs` below.
        Rule::new(kind, rule_params(kind, values))
    }

    /// Checked [`Rule::from_pairs`]: unknown kind or malformed
    /// parameters are a clean `Err` with the same message,
    /// never a panic. (This composition previously had no
    /// checked twin, unlike its two halves.)
    pub fn try_from_pairs(kind: &str, values: &[(&str, &str)]) -> Result<Rule, String> {
        Rule::try_new(kind, try_rule_params(kind, values)?)
    }

    /// Checked [`Rule::get`]: an absent parameter (hand-built
    /// rule bypassing [`Rule::try_new`]) is a clean `Err` with
    /// the same message, never a panic.
    pub fn try_get(&self, key: &str) -> Result<&str, String> {
        self.get_opt(key).ok_or_else(|| {
            format!(
                "rule {} has no parameter {}",
                py_repr_str(&self.kind),
                py_repr_str(key)
            )
        })
    }

    /// The value of one parameter. Panics if absent (Python raises
    /// `KeyError`); use [`Rule::try_get`] / [`Rule::get_opt`] for
    /// hand-built rules.
    pub fn get(&self, key: &str) -> &str {
        self.try_get(key).unwrap_or_else(|e| panic!("{e}"))
    }

    /// Optional value by key. A hand-built rule with a duplicated
    /// key (corrupt; [`Rule::try_new`] refuses it) reads its first
    /// occurrence, matching [`Rule::to_json`].
    pub fn get_opt(&self, key: &str) -> Option<&str> {
        self.params
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v.as_str())
    }

    /// Python `to_dict()` as a JSON string. Note Python's dict keeps
    /// params in sorted storage order; so does this.
    pub fn to_json(&self) -> String {
        // A hand-built rule with a duplicated key must not emit
        // a JSON object with duplicate keys (parsers would keep
        // the last, `get` reads the first -- silent divergence).
        // Keep the first occurrence, as `get_opt` does. Valid
        // rules have unique keys and are byte-identical.
        let mut seen: Vec<&str> = Vec::new();
        let mut params: Vec<String> = Vec::new();
        for (k, v) in &self.params {
            if seen.contains(&k.as_str()) {
                continue;
            }
            seen.push(k.as_str());
            params.push(format!("{}: {}", json_str(k), json_str(v)));
        }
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
    ///
    /// Tightened beyond the Python original (adversarial audit
    /// 2026-12-20): empty `task_id`, empty or duplicated
    /// alphabets, an ideal whose `cells` shape disagrees with
    /// its dimensions, and corrupt ideal tokens are all `Err`.
    /// Empty `rules` stays legal (compositional tasks carry
    /// none; the difficulty floor is a separate gate).
    ///
    /// Deliberately still permissive, by downstream design:
    /// malformed/unknown/duplicated rules and ideal blocks
    /// outside the alphabets are accepted here, because the
    /// audit layer relabels and measures corrupt hand-built
    /// tasks without panicking, and the certificate gate
    /// (`verify_task_certificate`) is the validator that
    /// rejects them cleanly. Tightening this constructor
    /// against them was tried and broke those designed paths
    /// (engine-audit tests), so the container stays a container
    /// for exactly those two classes.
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
        let task_id = task_id.into();
        let shape_kind = shape_kind.into();
        let symbol_mode = symbol_mode.into();
        let mut rules = rules;
        rules.sort_by_key(rule_sort_key);
        if task_id.is_empty() {
            return Err("task_id must not be empty".into());
        }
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
        if allowed_symbols.is_empty() || allowed_colors.is_empty() {
            return Err("task alphabets must not be empty".into());
        }
        for (name, alphabet) in [
            ("allowed_symbols", &allowed_symbols),
            ("allowed_colors", &allowed_colors),
        ] {
            let mut sorted = alphabet.clone();
            sorted.sort();
            sorted.dedup();
            if sorted.len() != alphabet.len() {
                return Err(format!("{name} must not contain duplicates"));
            }
        }
        // The ideal must be a real drawing of the declared size:
        // `cells` shape and block positions are re-validated
        // (a hand-built literal can disagree with width/height)
        // and its tokens must be valid. Candidate drawings stay
        // permissive for scoring; the reference ideal does not
        // get that pass. Ideal blocks outside the alphabets are
        // NOT rejected here (see the doc comment: audit
        // stereotypy measures search space from the alphabets
        // alone, and the certificate gate rejects such tasks).
        Drawing::try_new(width, height, ideal.cells.clone())?;
        for block in ideal.filled_cells() {
            if !is_valid_token(&block.color) || !is_valid_token(&block.symbol) {
                return Err(format!(
                    "ideal block at ({}, {}) carries a corrupt token",
                    block.x, block.y
                ));
            }
        }
        Ok(Task {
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
            // A hand-mutated NaN/infinite fraction must not emit
            // invalid JSON (`NaN` is not JSON); null says "no
            // value" honestly instead of inventing a number.
            json_f64(self.position_rule_fraction),
            self.global_only_unique
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::blocks::Block;

    #[test]
    fn try_from_pairs_checked_twin() {
        let ok = Rule::try_from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "2"),
                ("op", "=="),
            ],
        )
        .unwrap();
        assert_eq!(
            ok,
            Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "2"),
                    ("op", "==")
                ]
            )
        );
        assert!(Rule::try_from_pairs("bogus", &[]).is_err());
        assert!(Rule::try_from_pairs("count", &[("target", "color")]).is_err());
    }

    #[test]
    fn rule_params_validation() {
        assert_eq!(RULE_KINDS.len(), 11);
        assert_eq!(SHAPE_KINDS.len(), 10);
        assert_eq!(rule_param_order("count"), ["target", "value", "n", "op"]);
        assert_eq!(
            try_rule_param_order("count"),
            Ok(["target", "value", "n", "op"].as_slice())
        );
        assert_eq!(
            try_rule_param_order("bogus"),
            Err("unknown rule kind 'bogus'".to_string())
        );
        let hand = Rule {
            kind: "count".to_string(),
            params: vec![("n".to_string(), "3".to_string())],
        };
        assert_eq!(hand.try_get("n"), Ok("3"));
        assert_eq!(
            hand.try_get("op"),
            Err("rule 'count' has no parameter 'op'".to_string())
        );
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

    #[test]
    fn task_checked_constructor_rejects_corrupt_hand_built() {
        use crate::blocks::Block;
        let ideal = || Drawing::from_cells(1, 1, [Block::new(0, 0, "red", "*")]);
        let sym = || vec!["*".to_string()];
        let col = || vec!["red".to_string()];
        let mk =
            |id: &str, syms: Vec<String>, cols: Vec<String>, rules: Vec<Rule>, ideal: Drawing| {
                Task::try_new(id, 1, 1, 1, "line", "constrained", syms, cols, rules, ideal)
            };
        // Each corrupt class is a clean Err (all were accepted
        // before the 2026-12-20 audit).
        assert!(mk("", sym(), col(), vec![], ideal()).is_err());
        assert!(mk("t", vec![], col(), vec![], ideal()).is_err());
        assert!(mk("t", sym(), vec![], vec![], ideal()).is_err());
        assert!(mk("t", vec!["*".into(), "*".into()], col(), vec![], ideal()).is_err());
        assert!(mk(
            "t",
            sym(),
            vec!["red".into(), "red".into()],
            vec![],
            ideal()
        )
        .is_err());
        // Deliberately permissive (downstream audit design;
        // the certificate gate rejects these): ideal outside
        // the alphabets, unknown/malformed/duplicated rules.
        assert!(mk("t", vec!["#".into()], vec!["blue".into()], vec![], ideal()).is_ok());
        assert!(mk(
            "t",
            sym(),
            col(),
            vec![Rule {
                kind: "bogus".into(),
                params: vec![]
            }],
            ideal()
        )
        .is_ok());
        let dup = Rule::from_pairs("symmetry", &[("axis", "vertical")]);
        assert!(mk("t", sym(), col(), vec![dup.clone(), dup], ideal()).is_ok());
        // Ragged ideal cells / wrong block position / corrupt
        // ideal token, all via struct literals.
        let ragged = Drawing {
            width: 1,
            height: 1,
            cells: vec![vec![Some(Block::new(0, 0, "red", "*")), None], vec![]],
        };
        assert!(mk("t", sym(), col(), vec![], ragged).is_err());
        let wrong_pos = Drawing {
            width: 1,
            height: 1,
            cells: vec![vec![Some(Block::new(5, 5, "red", "*"))]],
        };
        assert!(mk("t", sym(), col(), vec![], wrong_pos).is_err());
        let corrupt = Drawing {
            width: 1,
            height: 1,
            cells: vec![vec![Some(Block {
                x: 0,
                y: 0,
                color: "a b".into(),
                symbol: "".into(),
            })]],
        };
        assert!(mk("t", sym(), col(), vec![], corrupt).is_err());
        // Empty rules stays legal.
        assert!(mk("t", sym(), col(), vec![], ideal()).is_ok());
        // Non-finite fraction serialises as null, never NaN.
        let mut t = mk("t", sym(), col(), vec![], ideal()).unwrap();
        t.position_rule_fraction = f64::NAN;
        assert!(t.to_json().contains("\"position_rule_fraction\": null"));
        t.position_rule_fraction = f64::INFINITY;
        assert!(!t.to_json().contains("inf"));
        t.position_rule_fraction = 0.25;
        assert!(t.to_json().contains("\"position_rule_fraction\": 0.25"));
    }

    #[test]
    fn plain_token_and_duplicate_json() {
        // Audit 2026-12-20: canonical-text delimiters and control
        // characters in a value were accepted as plain tokens.
        for bad in ["a|b", "a;b", "a\u{1}b", "a b", ""] {
            assert!(
                try_rule_params(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", bad),
                        ("n", "1"),
                        ("op", "==")
                    ]
                )
                .is_err(),
                "{bad:?}"
            );
        }
        // Context delimiters that are part of values stay legal.
        assert!(try_rule_params(
            "equal_division",
            &[("target", "color"), ("values", "red,blue"), ("each", "1")]
        )
        .is_ok());
        assert!(try_rule_params(
            "adjacency_ban",
            &[
                ("first", "color:red"),
                ("second", "symbol:*"),
                ("direction", "any"),
                ("radius", "1")
            ]
        )
        .is_ok());
        // Hand-built duplicate key: JSON keeps the first, like get.
        let dup = Rule {
            kind: "symmetry".into(),
            params: vec![
                ("axis".into(), "vertical".into()),
                ("axis".into(), "horizontal".into()),
            ],
        };
        assert_eq!(dup.get("axis"), "vertical");
        assert_eq!(
            dup.to_json(),
            "{\"kind\": \"symmetry\", \"params\": {\"axis\": \"vertical\"}}"
        );
    }
}
