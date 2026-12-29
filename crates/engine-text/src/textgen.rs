//! Text generation: port of `engine/textgen.py`.
//!
//! Three texts per task, all derived from the same task:
//! * [`describe`] -- the canonical text (round-trip surface).
//! * [`prompt`] -- full-precision WRITE prompt (never states the
//!   ideal's cells; TASK/SEED never appear in any prompt).
//! * [`read_prompt`] -- READ prompt with the fixed format example.
//! * [`prompt_symbol`] / [`format_drawing_symbol`] /
//!   [`parse_symbol_answer`] -- the symbol-format variant surface
//!   (colour letter + symbol per cell, `..` empty).
//!
//! Strings are byte-identical to the Python engine; divergence is
//! a bug (the ruler must not change).

use engine_core::blocks::{Block, Drawing, COLORS};
use engine_core::program::{rule_param_order, rule_sort_key, Rule, Task, RULE_KINDS, SHAPE_KINDS};
use engine_core::py_repr_str;
use std::collections::BTreeMap;

/// Worked example of the canonical description format, shown in
/// every READ prompt. Fixed tiny task, no TASK/SEED lines.
pub const READ_FORMAT_EXAMPLE: &str = "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *,#\nCOLORS red,blue\nROW 0: 0-1 red *\nRULE count target=color value=red n=2 op===\nUNIQUE no\nEND";

/// Colour name -> single-letter code for the symbol format.
pub const COLOR_CODES: [(&str, &str); 8] = [
    ("red", "R"),
    ("blue", "B"),
    ("green", "G"),
    ("yellow", "Y"),
    ("orange", "O"),
    ("purple", "P"),
    ("black", "X"),
    ("white", "W"),
];

/// Color code.
pub fn color_code(color: &str) -> Option<&'static str> {
    COLOR_CODES
        .iter()
        .find(|(c, _)| *c == color)
        .map(|(_, v)| *v)
}

/// Code color.
pub fn code_color(code: char) -> Option<&'static str> {
    COLOR_CODES
        .iter()
        .find(|(_, v)| v.starts_with(code))
        .map(|(c, _)| *c)
}

fn range_text(a: usize, b: usize) -> String {
    if a == b {
        format!("{a}")
    } else {
        format!("{a}-{b}")
    }
}

fn row_runs(drawing: &Drawing, y: usize) -> Vec<(usize, usize, Block)> {
    // Safe cell access: a hand-built ragged ideal (cells shape
    // disagreeing with width/height) must not panic describe().
    let cell = |x: usize| {
        drawing
            .cells
            .get(y)
            .and_then(|row| row.get(x))
            .and_then(|c| c.as_ref())
    };
    let mut runs = Vec::new();
    let mut x = 0;
    while x < drawing.width {
        let block = match cell(x) {
            Some(b) => b.clone(),
            None => {
                x += 1;
                continue;
            }
        };
        let x0 = x;
        while x + 1 < drawing.width {
            match cell(x + 1) {
                Some(next) if next.color == block.color && next.symbol == block.symbol => {
                    x += 1;
                }
                _ => break,
            }
        }
        runs.push((x0, x, block));
        x += 1;
    }
    runs
}

/// Canonical integer spelling for a rule parameter: optional
/// minus, digits, no leading zeros, no `-0`, fits `i64` --
/// exactly what generation emits. `+2`, `02` and `abc` are not
/// canonical counts, and accepting them let a prompt state a
/// rule the checker cannot evaluate while correspondence still
/// passed (2026-12-20 audit).
pub(crate) fn canonical_int(text: &str) -> Option<i64> {
    let digits = text.strip_prefix('-').unwrap_or(text);
    if digits.is_empty()
        || !digits.chars().all(|c| c.is_ascii_digit())
        || (digits.len() > 1 && digits.starts_with('0'))
        || text == "-0"
    {
        return None;
    }
    text.parse::<i64>().ok()
}

/// Semantic parameter domains for a rule, mirroring
/// `engine_rules::validate_rule_params` (engine-text cannot
/// depend on engine-rules): known kind, exactly the required
/// parameters with no duplicates or extras, integer parameters
/// in canonical spelling, enum parameters holding a documented
/// value. A rule failing this must never be rendered as a
/// different, valid-looking specification (an unknown count op
/// previously rendered as "At most", an unknown symmetry axis
/// as a stated axis, and `n=abc` passed correspondence).
pub(crate) fn rule_params_valid(rule: &Rule) -> bool {
    if !RULE_KINDS.contains(&rule.kind.as_str()) {
        return false;
    }
    let order = rule_param_order(&rule.kind);
    let mut keys: Vec<&str> = rule.params.iter().map(|(k, _)| k.as_str()).collect();
    keys.sort_unstable();
    let mut want: Vec<&str> = order.to_vec();
    want.sort_unstable();
    if keys != want {
        return false;
    }
    if rule
        .params
        .iter()
        .any(|(_, v)| v.is_empty() || v.chars().any(|c| c.is_whitespace()))
    {
        return false;
    }
    let int = |key: &str| rule.get_opt(key).and_then(canonical_int).is_some();
    let target = matches!(rule.get_opt("target"), Some("color" | "symbol"));
    let op = matches!(rule.get_opt("op"), Some("==" | ">=" | "<="));
    match rule.kind.as_str() {
        "count" => target && op && int("n"),
        "percentage" => target && op && int("p"),
        "mixed" => target && int("n1") && int("p2"),
        "equal_division" => target && int("each"),
        "adjacency_ban" | "adjacency_require" => {
            let side = |key: &str| match rule.get_opt(key).unwrap_or("").split_once(':') {
                Some(("color" | "symbol", v)) => !v.is_empty(),
                _ => false,
            };
            side("first")
                && side("second")
                && matches!(rule.get_opt("direction"), Some("any" | "left" | "right"))
                && matches!(rule.get_opt("radius"), Some("1" | "2"))
        }
        "position" => int("x") && int("y"),
        "symmetry" => matches!(
            rule.get_opt("axis"),
            Some("vertical" | "horizontal" | "both")
        ),
        "tiling" => int("period_x") && int("period_y"),
        "exclusion" => int("x0") && int("y0") && int("x1") && int("y1"),
        "construction" => {
            rule.get_opt("shape") == Some("pyramid")
                && int("apex_x")
                && int("apex_y")
                && int("rows")
        }
        _ => false,
    }
}

/// Whether a `count` rule holds on `drawing`; `None` for other
/// kinds or a corrupt count rule. Used to stop a stated RULE
/// line that contradicts the drawing it accompanies from being
/// silently ignored while the answer scores correct.
pub(crate) fn count_rule_holds(rule: &Rule, drawing: &Drawing) -> Option<bool> {
    if rule.kind != "count" || !rule_params_valid(rule) {
        return None;
    }
    let (target, value) = (rule.get_opt("target")?, rule.get_opt("value")?);
    let n = canonical_int(rule.get_opt("n")?)?;
    let held = drawing
        .cells
        .iter()
        .flatten()
        .filter_map(|c| c.as_ref())
        .filter(|b| {
            if target == "color" {
                b.color == value
            } else {
                b.symbol == value
            }
        })
        .count() as i64;
    Some(match rule.get_opt("op")? {
        "==" => held == n,
        ">=" => held >= n,
        "<=" => held <= n,
        _ => return None,
    })
}

fn rule_line(rule: &Rule) -> String {
    // Hand-built corrupt rules (unknown kind, missing parameter)
    // render as visibly non-canonical text instead of panicking;
    // parse_rule_line then rejects them, failing closed.
    if !RULE_KINDS.contains(&rule.kind.as_str()) {
        let params: Vec<String> = rule
            .params
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect();
        return format!("RULE {} {}", rule.kind, params.join(" "))
            .trim_end()
            .to_string();
    }
    let order = rule_param_order(&rule.kind);
    // Duplicated or extra parameters were silently dropped /
    // overwritten by the by-key map below, so describe() stated
    // a different rule than the task carried. Render them raw:
    // visibly non-canonical, and parse_rule_line rejects it.
    let has_dup_or_extra = rule.params.iter().enumerate().any(|(i, (k, _))| {
        !order.contains(&k.as_str()) || rule.params[..i].iter().any(|(prev, _)| prev == k)
    });
    if has_dup_or_extra {
        let params: Vec<String> = rule
            .params
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect();
        return format!("RULE {} {}", rule.kind, params.join(" "))
            .trim_end()
            .to_string();
    }
    let by_key: BTreeMap<&str, &str> = rule
        .params
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    let params: Vec<String> = order
        .iter()
        .map(|k| format!("{k}={}", by_key.get(k).copied().unwrap_or("?")))
        .collect();
    format!("RULE {} {}", rule.kind, params.join(" "))
        .trim_end()
        .to_string()
}

/// Rule parameter or "?" for a hand-built corrupt rule: prompt
/// rendering must not panic, and the "?" makes the prompt fail
/// prompt_ast correspondence instead of silently specifying a
/// different task.
fn param<'a>(rule: &'a Rule, key: &str) -> &'a str {
    rule.get_opt(key).unwrap_or("?")
}

/// Canonical one-line text stating `rule` exactly.
pub fn describe_rule(rule: &Rule) -> String {
    rule_line(rule)
}

/// Python `_PARAM_RE.findall`: `([A-Za-z_][A-Za-z0-9_]*)=(\S+)`
/// scanned left to right, non-overlapping.
fn param_findall(text: &str) -> Vec<(String, String)> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_ascii_alphabetic() || c == '_' {
            let start = i;
            i += 1;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            if i < chars.len() && chars[i] == '=' {
                let key: String = chars[start..i].iter().collect();
                i += 1;
                let vstart = i;
                while i < chars.len() && !chars[i].is_whitespace() {
                    i += 1;
                }
                if i > vstart {
                    let value: String = chars[vstart..i].iter().collect();
                    out.push((key, value));
                    continue;
                }
            }
            // No match at this start; regex engine advances one char.
            i = start + 1;
        } else {
            i += 1;
        }
    }
    out
}

/// Parse one canonical `RULE ...` line back into a Rule. Err on a
/// malformed line, unknown kind, or non-canonical spelling.
pub fn parse_rule_line(line: &str) -> Result<Rule, String> {
    let stripped = line.trim();
    // re.fullmatch(r"RULE (\S+)(?: (.*))?", line.strip())
    let rest = stripped
        .strip_prefix("RULE ")
        .ok_or_else(|| format!("bad RULE line: {}", py_repr_str(line)))?;
    let (kind, params_text) = match rest.find(' ') {
        Some(idx) => {
            let (k, p) = rest.split_at(idx);
            if k.is_empty() || k.chars().any(|c| c.is_whitespace()) {
                return Err(format!("bad RULE line: {}", py_repr_str(line)));
            }
            (k, &p[1..])
        }
        None => (rest, ""),
    };
    if kind.is_empty() || kind.chars().any(|c| c.is_whitespace()) {
        return Err(format!("bad RULE line: {}", py_repr_str(line)));
    }
    if !RULE_KINDS.contains(&kind) {
        return Err(format!("unknown rule kind {}", py_repr_str(kind)));
    }
    let params_map: BTreeMap<String, String> = param_findall(params_text).into_iter().collect();
    let pairs: Vec<(&str, &str)> = params_map
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    let params = engine_core::program::try_rule_params(kind, &pairs)?;
    let rule = Rule::try_new(kind, params)?;
    if !rule_params_valid(&rule) {
        return Err(format!(
            "RULE line parameters are outside their documented domains: {}",
            py_repr_str(line)
        ));
    }
    if rule_line(&rule) != stripped {
        return Err(format!("RULE line is not canonical: {}", py_repr_str(line)));
    }
    Ok(rule)
}

/// The canonical minimal text for `task` (TASK/SEED bookkeeping
/// lines included; see [`strip_task_seed_lines`]).
/// **Scorer-side only, never executor-facing**: the ROW lines
/// are the ideal itself and TASK/SEED are engine-private, so
/// a description in an executor file hands over the answer
/// (red/blue 2026-12-26). Executor files carry `prompt` /
/// `prompt_symbol` only (engine-cli schema-3 executor view,
/// which rejects description/TASK/SEED content).
pub fn describe(task: &Task) -> String {
    let mut lines = vec![
        format!("TASK {}", task.task_id),
        format!("SEED {}", task.seed),
        format!("SIZE {} {}", task.width, task.height),
        format!("SHAPE {}", task.shape_kind),
        format!("MODE {}", task.symbol_mode),
        format!("SYMBOLS {}", task.allowed_symbols.join(",")),
        format!("COLORS {}", task.allowed_colors.join(",")),
    ];
    for y in 0..task.height {
        let runs = row_runs(&task.ideal, y);
        if runs.is_empty() {
            continue;
        }
        let parts: Vec<String> = runs
            .iter()
            .map(|(x0, x1, block)| {
                format!("{} {} {}", range_text(*x0, *x1), block.color, block.symbol)
            })
            .collect();
        lines.push(format!("ROW {y}: {}", parts.join(" | ")));
    }
    let mut rules: Vec<&Rule> = task.rules.iter().collect();
    rules.sort_by_key(|r| rule_sort_key(r));
    for rule in rules {
        lines.push(rule_line(rule));
    }
    lines.push(format!("UNIQUE {}", if task.unique { "yes" } else { "no" }));
    lines.push("END".to_string());
    lines.join("\n") + "\n"
}

/// Remove TASK/SEED bookkeeping lines from a canonical
/// description. One definition, in `engine-verify` (the READ
/// comparison there strips both sides); this was a second,
/// identical copy before 2026-12-23.
pub fn strip_task_seed_lines(text: &str) -> String {
    engine_verify::verify::strip_task_seed_lines(text)
}

fn rule_sentence(rule: &Rule) -> String {
    // A corrupt rule (unknown op/axis/target, non-integer count,
    // duplicated/extra/missing parameter) must not be rendered
    // as a different valid specification: an unknown count op
    // previously became "At most" and an unknown percentage op
    // "exactly". Render it visibly unknown; correspondence
    // then fails closed.
    if !rule_params_valid(rule) {
        return format!("Unknown rule {}", py_repr_str(&rule.kind));
    }
    match rule.kind.as_str() {
        "count" => {
            if param(rule, "op") == "==" {
                format!(
                    "Exactly {} blocks hold {} {}",
                    param(rule, "n"),
                    param(rule, "target"),
                    param(rule, "value")
                )
            } else {
                format!(
                    "{} {} blocks hold {} {}",
                    if param(rule, "op") == ">=" {
                        "At least"
                    } else {
                        "At most"
                    },
                    param(rule, "n"),
                    param(rule, "target"),
                    param(rule, "value")
                )
            }
        }
        "percentage" => format!(
            "The number of blocks holding {} {} is {} {} percent of all filled blocks, rounded half up to a whole number of blocks",
            param(rule, "target"),
            param(rule, "value"),
            match param(rule, "op") {
                ">=" => "at least",
                "<=" => "at most",
                _ => "exactly",
            },
            param(rule, "p")
        ),
        "mixed" => format!(
            "Exactly {} blocks hold {} {}, and among the remaining blocks the number holding {} {} is exactly {} percent of the remaining blocks, rounded half up to a whole number of blocks",
            param(rule, "n1"),
            param(rule, "target"),
            param(rule, "value1"),
            param(rule, "target"),
            param(rule, "value2"),
            param(rule, "p2")
        ),
        "equal_division" => format!(
            "The filled blocks are divided equally among {} {}, {} each",
            param(rule, "target"),
            param(rule, "values"),
            param(rule, "each")
        ),
        "adjacency_ban" | "adjacency_require" => format!(
            "A block of {} {} a block of {} {}",
            param(rule, "first"),
            if rule.kind == "adjacency_ban" {
                "must not have"
            } else {
                "must have"
            },
            param(rule, "second"),
            match (param(rule, "radius"), param(rule, "direction")) {
                ("2", "left") => "in the same row, one or two cells to the left",
                ("2", "right") => "in the same row, one or two cells to the right",
                ("2", _) => "in the same row, one or two cells away on either side",
                (_, "left") => "in the immediately neighbouring cell to the left",
                (_, "right") => "in the immediately neighbouring cell to the right",
                _ => "in one of the four side-sharing neighbouring cells",
            }
        ),
        "position" => format!(
            "The block at x={}, y={} must be {} {}",
            param(rule, "x"),
            param(rule, "y"),
            param(rule, "color"),
            param(rule, "symbol")
        ),
        "symmetry" => match param(rule, "axis") {
            "both" => {
                "The drawing is symmetric across both the vertical and horizontal axes".to_string()
            }
            axis => format!("The drawing is symmetric across the {axis} axis"),
        },
        "tiling" => format!(
            "For every filled cell, any filled cell shifted right by {} block(s), shifted down by {} block(s), or shifted by both amounts together holds the same colour and symbol; empty cells are not constrained by this rule",
            param(rule, "period_x"),
            param(rule, "period_y")
        ),
        "exclusion" => format!(
            "The rectangle from x={}, y={} to x={}, y={} is empty",
            param(rule, "x0"),
            param(rule, "y0"),
            param(rule, "x1"),
            param(rule, "y1")
        ),
        "construction" => format!(
            "Every cell of the {} with apex at x={}, y={} and {} rows (row widths 1, 3, 5 and so on downward) is filled; this rule alone does not forbid filled cells elsewhere",
            param(rule, "shape"),
            param(rule, "apex_x"),
            param(rule, "apex_y"),
            param(rule, "rows")
        ),
        other => format!("Unknown rule {}", py_repr_str(other)),
    }
}

/// The answer-format sentence closing every word-format WRITE
/// prompt: exactly the form [`engine_verify`] parses and scores
/// (`height` lines of `width` comma-separated `colour=symbol`
/// cells, `.` empty). Audit 2026-12-20: the prompt previously
/// stated the rules but never the answer format, so a model
/// shown the prompt as-is (the UI measurement path, any battery
/// consumer) could not know the scored form — external runners
/// appended their own header, the engine's own prompt did not.
/// Prompt-only change: seeds, rules and ideals are unchanged;
/// word-prompt text differs from the uploaded version, so
/// prompt-level comparisons across that boundary are not the
/// same ruler wording. Shared with `prompt_ast` so the
/// correspondence parser requires this exact sentence.
pub fn answer_format_sentence(width: usize, height: usize) -> String {
    format!(
        "ANSWER FORM (exact): answer with ONLY the drawing: {height} lines \
         in top-to-bottom order, each line {width} cells separated by \
         commas with no spaces; each cell is colour=symbol, or . for an \
         empty cell. No explanation, no other text, no code fence. \
         Requested exact form: no blank lines, no leading or trailing \
         spaces, no trailing newline. (Declared scoring equivalence: \
         blank lines or leading/trailing whitespace alone never change \
         correctness — form defect only; spaces around a cell or its = \
         sign, or an empty token instead of . for an empty cell, are \
         likewise form defects only and never change the verdict.) Skeleton: one line of {width} comma-separated cells, repeated {height} times."
    )
}

/// The task specification sentences (grid, shape label,
/// alphabets, rules, uniqueness claim) without the
/// answer-format sentence. The symbol-format prompt states its
/// own two-character form in its head, so its body is this
/// specification only — appending the word-format sentence
/// there would contradict the head.
fn prompt_spec(task: &Task) -> String {
    let mut sentences = vec![
        format!(
            "Draw on a {} by {} grid of blocks, x from 0 to {} left to right, y from 0 to {} top to bottom.",
            task.width,
            task.height,
            task.width.saturating_sub(1),
            task.height.saturating_sub(1)
        ),
        format!(
            "The base shape family is {}; that label is not an extra rule, and the general rules below are the complete specification, including any empty cells or deviations they require.",
            task.shape_kind.replace('_', " ")
        ),
    ];
    if task.symbol_mode == "constrained" {
        sentences.push(format!(
            "Use only these symbols: {}. Use only these colours: {}.",
            task.allowed_symbols.join(", "),
            task.allowed_colors.join(", ")
        ));
    } else {
        sentences.push(format!(
            "Any symbol may be used. Use only these colours: {}.",
            task.allowed_colors.join(", ")
        ));
    }
    let rule_text: Vec<String> = task.rules.iter().map(|r| rule_sentence(r) + ".").collect();
    sentences.push(format!("General rules: {}", rule_text.join(" ")));
    if task.unique {
        sentences.push("There is exactly one drawing that satisfies all the rules.".to_string());
    }
    sentences.join(" ")
}

/// Full-precision WRITE prompt: the specification plus the
/// exact answer format the scorer accepts. Never states the
/// ideal's cells, TASK, or SEED.
pub fn prompt(task: &Task) -> String {
    format!(
        "{} {}",
        prompt_spec(task),
        answer_format_sentence(task.width, task.height)
    )
}

/// Render `drawing` in the symbol format (colour letter + symbol
/// per cell, `..` empty). Err if a colour has no code or a symbol
/// is not a single character.
pub fn try_format_drawing_symbol(drawing: &Drawing) -> Result<Vec<String>, String> {
    let mut rows = Vec::new();
    for y in 0..drawing.height {
        let mut parts = String::new();
        for x in 0..drawing.width {
            match drawing
                .cells
                .get(y)
                .and_then(|row| row.get(x))
                .and_then(|c| c.as_ref())
            {
                None => parts.push_str(".."),
                Some(block) => {
                    let code = color_code(&block.color).ok_or_else(|| {
                        format!(
                            "colour {} has no symbol-format code",
                            py_repr_str(&block.color)
                        )
                    })?;
                    if block.symbol.chars().count() != 1 {
                        return Err(format!(
                            "symbol {} is not a single character, so it cannot be written in the symbol format",
                            py_repr_str(&block.symbol)
                        ));
                    }
                    parts.push_str(code);
                    parts.push_str(&block.symbol);
                }
            }
        }
        rows.push(parts);
    }
    Ok(rows)
}

/// Format the drawing symbol as text.
pub fn format_drawing_symbol(drawing: &Drawing) -> Vec<String> {
    try_format_drawing_symbol(drawing).unwrap_or_else(|e| panic!("{e}"))
}

/// Parse a symbol-format answer (total, never panics). Delegates to
/// the core verifier's port of the same Python function so the two
/// surfaces cannot drift. `colors=None` allows every engine colour;
/// `symbols=None` allows any single valid symbol character.
pub fn parse_symbol_answer(
    answer: &str,
    width: usize,
    height: usize,
    colors: Option<&[String]>,
    symbols: Option<&[String]>,
) -> (Drawing, Vec<String>) {
    let default_colors: Vec<String> = COLORS.iter().map(|s| s.to_string()).collect();
    let colors_ref: &[String] = colors.unwrap_or(&default_colors);
    engine_verify::verify::parse_symbol_answer(answer, width, height, colors_ref, symbols)
}

/// Replace whole-word colour names with their codes (Python
/// `_COLOR_WORD_RE` with `\b` boundaries, longest names first).
fn replace_color_words(text: &str) -> String {
    let mut names: Vec<&str> = COLOR_CODES.iter().map(|(c, _)| *c).collect();
    names.sort_by_key(|n| std::cmp::Reverse(n.len()));
    let chars: Vec<char> = text.chars().collect();
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        let mut matched: Option<&str> = None;
        if i == 0 || !is_word(chars[i - 1]) {
            for name in &names {
                let nchars: Vec<char> = name.chars().collect();
                if i + nchars.len() <= chars.len()
                    && chars[i..i + nchars.len()] == nchars[..]
                    && (i + nchars.len() == chars.len() || !is_word(chars[i + nchars.len()]))
                {
                    matched = Some(name);
                    break;
                }
            }
        }
        match matched {
            Some(name) => {
                if let Some(code) = color_code(name) {
                    out.push_str(code);
                }
                i += name.chars().count();
            }
            None => {
                out.push(chars[i]);
                i += 1;
            }
        }
    }
    out
}

/// Full-precision WRITE prompt in the symbol format.
pub fn prompt_symbol(task: &Task) -> String {
    let mut legend_colors: Vec<&str> = Vec::new();
    for color in &task.allowed_colors {
        if color_code(color).is_some() && !legend_colors.contains(&color.as_str()) {
            legend_colors.push(color.as_str());
        }
    }
    let legend: Vec<String> = legend_colors
        .iter()
        .filter_map(|c| color_code(c).map(|code| format!("{code}={c}")))
        .collect();
    let head = format!(
        "You are solving a drawing task. No internet, no tools, no search. \
         Think as long as you need, then answer with ONLY the drawing: \
         {} lines, each line exactly {} characters. Each cell is two \
         characters: a colour letter followed by a symbol, for example \
         R- or B+. Colour letters: {}. An empty cell is .. (two dots). \
         No commas, no spaces, no explanation, just the drawing. \
         Requested exact form: no blank lines, no leading or trailing \
         spaces, no trailing newline. (Declared scoring equivalence: \
         blank lines or leading/trailing whitespace alone never change \
         correctness — form defect only; spaces around a cell or its = \
         sign, or an empty token instead of . for an empty cell, are \
         likewise form defects only and never change the verdict.)",
        task.height,
        task.width.saturating_mul(2),
        legend.join(", ")
    );
    let body = replace_color_words(&prompt_spec(task));
    head + "\n\n" + &body
}

/// READ prompt: drawing rows + canonical-format instruction with
/// the fixed worked example.
pub fn read_prompt(task: &Task) -> String {
    let rows = task.ideal.rows_as_text();
    let mut lines: Vec<String> = vec![
        "You are solving a reading task. No internet, no tools, no search.".into(),
        "Below is a drawing as rows of colour=symbol cells (. means empty). First, the description language is taught explicitly; the engine understands exactly that language and nothing else. Then find the SHORTEST description in this language that regenerates exactly this drawing. Correctness is exact regeneration; economy (ruler v2, diagnostic) is reported separately as min(1.25, reference_length / your_length) if correct, else 0. Any description in this language that regenerates the drawing exactly is correct.".into(),
        "".into(),
        crate::dsl::DSL_V2_RULES.into(),
        "".into(),
        crate::description::READ_TAUGHT_EXAMPLE.into(),
        "".into(),
        "Now describe THIS drawing:".into(),
        "".into(),
    ];
    lines.extend(rows);
    lines.push("".into());
    lines.push("ANSWER FORM (exact): reply with the description only — no explanation, no extra text, no code fence. First line SIZE <width> <height>, then the format lines in the order they apply, last line END. Keywords and colour names are case-sensitive, exactly single spaces inside a line, no spaces inside a region, canonical integers as stated in the language rules above. Requested exact form: no blank lines, no leading or trailing spaces, no trailing newline. (Declared scoring equivalence: blank lines, CRLF, or leading/trailing spaces on a line alone never change correctness — form defect only.) Skeleton:\nSIZE <width> <height>\n<format lines>\nEND".into());
    lines.join("\n")
}

// ---------------------------------------------------------------------------
// Parsing: parse_description (strict, exact inverse of describe)
// ---------------------------------------------------------------------------

/// Canonical decimal integer for the format (optional minus,
/// digits, no leading zeros/underscores/plus: exactly what
/// `describe` emits).
fn py_int(s: &str) -> Option<i64> {
    // Canonical spelling only: Python int() also accepts
    // underscores ("1_0"), a leading "+", and leading zeros,
    // none of which describe() ever emits; accepting them made
    // parse_description a non-inverse of describe.
    let t = s.trim();
    let digits = t.strip_prefix('-').unwrap_or(t);
    if digits.is_empty()
        || !digits.chars().all(|c| c.is_ascii_digit())
        || (digits.len() > 1 && digits.starts_with('0'))
    {
        return None;
    }
    t.parse::<i64>().ok()
}

/// Parse the description.
pub fn parse_description(text: &str) -> Result<Task, String> {
    if text.trim().is_empty() {
        return Err("description must be a non-empty string".into());
    }
    let mut lines: Vec<String> = engine_core::py_splitlines(text.trim())
        .into_iter()
        .map(|ln| ln.trim().to_string())
        .filter(|ln| !ln.is_empty())
        .collect();
    if lines.last().map(|s| s.as_str()) != Some("END") {
        return Err("description must end with an END line".into());
    }
    lines.pop();

    let mut fields: BTreeMap<String, String> = BTreeMap::new();
    let mut rows: BTreeMap<i64, Vec<(i64, i64, String, String)>> = BTreeMap::new();
    // Python dict preserves insertion order of ROW lines; block
    // order does not affect the drawing, but keep it anyway.
    let mut row_order: Vec<i64> = Vec::new();
    let mut rule_lines: Vec<String> = Vec::new();
    let mut unique = false;
    let mut seen_unique = false;
    let mut seen_headers: Vec<String> = Vec::new();

    for ln in &lines {
        if let Some(rest) = ln.strip_prefix("ROW ") {
            // re.fullmatch(r"ROW (\d+): (.+)", ln)
            let (y_text, runs_text) = rest
                .split_once(": ")
                .ok_or_else(|| format!("bad ROW line: {}", py_repr_str(ln)))?;
            if y_text.is_empty()
                || !y_text.chars().all(|c| c.is_ascii_digit())
                || (y_text.len() > 1 && y_text.starts_with('0'))
            {
                return Err(format!("bad ROW line: {}", py_repr_str(ln)));
            }
            let y: i64 = y_text
                .parse()
                .map_err(|_| format!("bad ROW line: {}", py_repr_str(ln)))?;
            if rows.contains_key(&y) {
                return Err(format!("duplicate ROW line for y={y}"));
            }
            let mut runs = Vec::new();
            for part in runs_text.split(" | ") {
                let part = part.trim();
                // re.fullmatch(r"(\d+)(?:-(\d+))? (\S+) (\S+)", part)
                let fields_p: Vec<&str> = part.split(' ').collect();
                if fields_p.len() != 3 {
                    return Err(format!("bad run in ROW line: {}", py_repr_str(part)));
                }
                let (x0, x1) = match fields_p[0].split_once('-') {
                    Some((a, b)) => {
                        if a.is_empty()
                            || b.is_empty()
                            || !a.chars().all(|c| c.is_ascii_digit())
                            || !b.chars().all(|c| c.is_ascii_digit())
                            || (a.len() > 1 && a.starts_with('0'))
                            || (b.len() > 1 && b.starts_with('0'))
                        {
                            return Err(format!("bad run in ROW line: {}", py_repr_str(part)));
                        }
                        (
                            a.parse::<i64>().map_err(|_| {
                                format!("bad run in ROW line: {}", py_repr_str(part))
                            })?,
                            b.parse::<i64>().map_err(|_| {
                                format!("bad run in ROW line: {}", py_repr_str(part))
                            })?,
                        )
                    }
                    None => {
                        if fields_p[0].is_empty()
                            || !fields_p[0].chars().all(|c| c.is_ascii_digit())
                            || (fields_p[0].len() > 1 && fields_p[0].starts_with('0'))
                        {
                            return Err(format!("bad run in ROW line: {}", py_repr_str(part)));
                        }
                        let v = fields_p[0]
                            .parse::<i64>()
                            .map_err(|_| format!("bad run in ROW line: {}", py_repr_str(part)))?;
                        (v, v)
                    }
                };
                if fields_p[1].is_empty()
                    || fields_p[2].is_empty()
                    || fields_p[1].chars().any(|c| c.is_whitespace())
                    || fields_p[2].chars().any(|c| c.is_whitespace())
                {
                    return Err(format!("bad run in ROW line: {}", py_repr_str(part)));
                }
                if x1 < x0 {
                    return Err(format!("bad run range in ROW line: {}", py_repr_str(part)));
                }
                runs.push((x0, x1, fields_p[1].to_string(), fields_p[2].to_string()));
            }
            row_order.push(y);
            rows.insert(y, runs);
        } else if ln.starts_with("RULE ") {
            if rule_lines.contains(ln) {
                return Err(format!("duplicate RULE line: {}", py_repr_str(ln)));
            }
            rule_lines.push(ln.clone());
        } else if let Some(rest) = ln.strip_prefix("UNIQUE ") {
            if seen_unique {
                return Err("duplicate UNIQUE line".into());
            }
            seen_unique = true;
            match rest.trim() {
                "yes" => unique = true,
                "no" => unique = false,
                other => {
                    return Err(format!("bad UNIQUE value: {}", py_repr_str(other)));
                }
            }
        } else {
            let (key, value) = match ln.split_once(' ') {
                Some((k, v)) => (k.to_string(), v.to_string()),
                None => (ln.clone(), String::new()),
            };
            if seen_headers.contains(&key) {
                return Err(format!("duplicate header line: {key}"));
            }
            if !matches!(
                key.as_str(),
                "TASK" | "SEED" | "SIZE" | "SHAPE" | "MODE" | "SYMBOLS" | "COLORS"
            ) {
                return Err(format!("unknown header line: {}", py_repr_str(ln)));
            }
            seen_headers.push(key.clone());
            fields.insert(key, value);
        }
    }

    for key in ["SIZE", "SHAPE", "MODE", "SYMBOLS", "COLORS"] {
        if !fields.contains_key(key) {
            return Err(format!("description is missing the {key} line"));
        }
    }
    if !seen_unique {
        // describe() always emits UNIQUE; its absence silently
        // defaulted to "no", a claim the text never made.
        return Err("description is missing the UNIQUE line".into());
    }
    let task_id = fields
        .get("TASK")
        .cloned()
        .unwrap_or_else(|| "UNKNOWN".into());
    if task_id.is_empty() || task_id.chars().any(|c| c.is_whitespace()) {
        return Err(format!("bad task id {}", py_repr_str(&task_id)));
    }
    let seed: u64 = if let Some(seed_text) = fields.get("SEED") {
        let v = py_int(seed_text)
            .ok_or_else(|| format!("bad SEED value {}", py_repr_str(seed_text)))?;
        if v < 0 {
            return Err(format!("seed must be non-negative, got {v}"));
        }
        v as u64
    } else {
        0
    };
    let size_parts: Vec<&str> = fields["SIZE"].split_whitespace().collect();
    if size_parts.len() != 2 {
        return Err(format!("bad SIZE line: {}", py_repr_str(&fields["SIZE"])));
    }
    let width_i = py_int(size_parts[0])
        .ok_or_else(|| format!("bad SIZE line: {}", py_repr_str(&fields["SIZE"])))?;
    let height_i = py_int(size_parts[1])
        .ok_or_else(|| format!("bad SIZE line: {}", py_repr_str(&fields["SIZE"])))?;
    if width_i <= 0 || height_i <= 0 {
        return Err(format!(
            "grid size must be positive, got {width_i}x{height_i}"
        ));
    }
    let (width, height) = (width_i as usize, height_i as usize);
    // Before any grid allocation: SIZE 100000 100000 previously
    // OOM-killed inside Drawing construction.
    crate::description::check_grid_size(width, height)?;
    let shape_kind = fields["SHAPE"].clone();
    if !SHAPE_KINDS.contains(&shape_kind.as_str()) {
        return Err(format!("unknown shape kind {}", py_repr_str(&shape_kind)));
    }
    let mode = fields["MODE"].clone();
    if mode != "constrained" && mode != "unconstrained" {
        return Err(format!("unknown symbol mode {}", py_repr_str(&mode)));
    }
    let symbols: Vec<String> = if fields["SYMBOLS"].is_empty() {
        Vec::new()
    } else {
        fields["SYMBOLS"]
            .split(',')
            .map(|s| s.to_string())
            .collect()
    };
    let colors: Vec<String> = if fields["COLORS"].is_empty() {
        Vec::new()
    } else {
        fields["COLORS"].split(',').map(|s| s.to_string()).collect()
    };
    // Declared alphabets must be non-empty valid tokens without
    // duplicates; empty SYMBOLS/COLORS previously parsed fine
    // alongside ROW ink using undeclared colours/symbols.
    for (name, alphabet) in [("SYMBOLS", &symbols), ("COLORS", &colors)] {
        if alphabet.is_empty()
            || alphabet
                .iter()
                .any(|t| !engine_core::blocks::is_valid_token(t))
            || (1..alphabet.len()).any(|i| alphabet[..i].contains(&alphabet[i]))
        {
            return Err(format!("bad {name} line: {}", py_repr_str(&fields[name])));
        }
    }

    let mut blocks: Vec<Block> = Vec::new();
    for y in &row_order {
        let runs = &rows[y];
        if !(0 <= *y && *y < height_i) {
            return Err(format!("ROW y={y} is outside the grid"));
        }
        for (x0, x1, color, symbol) in runs {
            if !(0 <= *x0 && *x0 < width_i && 0 <= *x1 && *x1 < width_i) {
                return Err(format!("run x={x0}-{x1} is outside the grid"));
            }
            if !colors.contains(color) {
                return Err(format!(
                    "ROW colour {} is not in COLORS",
                    py_repr_str(color)
                ));
            }
            if mode == "constrained" && !symbols.contains(symbol) {
                return Err(format!(
                    "ROW symbol {} is not in SYMBOLS",
                    py_repr_str(symbol)
                ));
            }
            for x in *x0..=*x1 {
                blocks.push(Block::try_new(
                    x as usize,
                    *y as usize,
                    color.clone(),
                    symbol.clone(),
                )?);
            }
        }
    }
    let drawing = Drawing::try_from_cells(width, height, blocks)?;
    if drawing.n_filled() < 1 {
        return Err("a description must describe at least one filled block".into());
    }

    let mut rules: Vec<Rule> = Vec::new();
    for ln in &rule_lines {
        let rule = parse_rule_line(ln)?;
        // A stated count rule that contradicts the drawing it
        // accompanies was silently carried along; the text then
        // described a task whose ideal violates its own rule.
        if count_rule_holds(&rule, &drawing) == Some(false) {
            return Err(format!(
                "RULE line contradicts the drawing: {}",
                py_repr_str(ln)
            ));
        }
        rules.push(rule);
    }
    rules.sort_by_key(rule_sort_key);

    let mut task = Task::try_new(
        task_id, seed, width, height, shape_kind, mode, symbols, colors, rules, drawing,
    )?;
    task.unique = unique;
    task.description = describe(&task);
    task.prompt = prompt(&task);
    Ok(task)
}

/// Rebuild a task from its canonical description.
pub fn generate_from_description(text: &str) -> Result<Task, String> {
    parse_description(text)
}

/// Round-trip report (Python `check_round_trip` dict).
#[derive(Clone, Debug, PartialEq)]
pub struct RoundTripReport {
    /// Whether this was checked.
    pub checked: usize,
    /// Mismatches.
    pub mismatches: usize,
    /// Details.
    pub details: Vec<String>,
}

/// Check the round trip.
pub fn check_round_trip(tasks: &[Task]) -> RoundTripReport {
    let mut details = Vec::new();
    for task in tasks {
        let text = describe(task);
        let back = match parse_description(&text) {
            Ok(t) => t,
            Err(e) => {
                details.push(format!("{}: parse failed: {e}", task.task_id));
                continue;
            }
        };
        if back != *task {
            details.push(format!(
                "{}: parsed task differs from generated task",
                task.task_id
            ));
        }
        if describe(&back) != text {
            details.push(format!(
                "{}: re-described text differs from original text",
                task.task_id
            ));
        }
        match generate_from_description(&text) {
            Ok(gen) if gen.description == text => {}
            _ => details.push(format!("{}: generate(describe) text differs", task.task_id)),
        }
    }
    RoundTripReport {
        checked: tasks.len(),
        mismatches: details.len(),
        details,
    }
}

/// Round trip check.
pub fn round_trip_check(tasks: &[Task]) -> RoundTripReport {
    check_round_trip(tasks)
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_core::blocks::Drawing;

    fn tiny_task() -> Task {
        let ideal = Drawing::from_cells(
            2,
            2,
            [Block::new(0, 0, "red", "*"), Block::new(1, 0, "red", "*")],
        );
        let mut task = Task::new(
            "T1",
            7,
            2,
            2,
            "line",
            "constrained",
            vec!["*".into(), "#".into()],
            vec!["red".into(), "blue".into()],
            vec![Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "2"),
                    ("op", "=="),
                ],
            )],
            ideal,
        );
        task.description = describe(&task);
        task.prompt = prompt(&task);
        task
    }

    #[test]
    fn describe_round_trips() {
        let task = tiny_task();
        assert_eq!(
            task.description,
            "TASK T1\nSEED 7\nSIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *,#\nCOLORS red,blue\nROW 0: 0-1 red *\nRULE count target=color value=red n=2 op===\nUNIQUE no\nEND\n"
        );
        let back = parse_description(&task.description).unwrap();
        assert_eq!(back, task);
        assert_eq!(describe(&back), task.description);
        let report = check_round_trip(&[task]);
        assert_eq!(report.mismatches, 0);
    }

    #[test]
    fn read_example_parses() {
        let task = parse_description(READ_FORMAT_EXAMPLE).unwrap();
        assert_eq!(task.task_id, "UNKNOWN");
        assert_eq!(task.seed, 0);
    }

    #[test]
    fn symbol_format() {
        let task = tiny_task();
        assert_eq!(format_drawing_symbol(&task.ideal), vec!["R*R*", "...."]);
        let (drawing, issues) = parse_symbol_answer(
            "R*R*\n....",
            2,
            2,
            Some(&task.allowed_colors),
            Some(&task.allowed_symbols),
        );
        assert!(issues.is_empty());
        assert_eq!(drawing, task.ideal);
        assert!(prompt_symbol(&task).contains("Colour letters: R=red, B=blue."));
        assert!(!prompt(&task).contains("TASK"));
        // Audit 2026-12-20: the word prompt states the exact
        // scored answer format; the symbol prompt states its
        // own form in the head and must not also carry the
        // word-format sentence (contradictory instructions).
        assert!(prompt(&task).ends_with(&answer_format_sentence(2, 2)));
        assert!(prompt(&task).contains("colour=symbol"));
        assert!(!prompt_symbol(&task).contains("colour=symbol"));
        assert!(!prompt_symbol(&task).contains("separated by commas"));
    }

    #[test]
    fn corrupt_hand_built_task_never_panics_or_leaks() {
        let mut task = tiny_task();
        task.task_id = "SECRETID".into();
        task.seed = 424242;
        for text in [prompt(&task), prompt_symbol(&task), read_prompt(&task)] {
            assert!(!text.contains("SECRETID"), "{text}");
            assert!(!text.contains("424242"), "{text}");
            assert!(!text.contains("TASK "), "{text}");
            assert!(!text.contains("SEED "), "{text}");
        }
        task.width = 0;
        task.height = 0;
        let _ = prompt(&task);
        let _ = prompt_symbol(&task);
        let _ = read_prompt(&task);
        let _ = describe(&task);
        task.rules = vec![Rule {
            kind: "bogus".into(),
            params: vec![],
        }];
        let _ = prompt(&task);
        let _ = describe(&task);
        let _ = describe_rule(&task.rules[0]);
        task.rules = vec![Rule {
            kind: "count".into(),
            params: vec![("target".into(), "color".into())],
        }];
        assert!(prompt(&task).contains("Unknown rule"));
        assert!(describe(&task).contains("op=?"));
    }

    #[test]
    fn parse_description_adversarial_rejected() {
        for text in [
            // huge grid: clean Err before allocation
            "SIZE 100000 100000\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0 red *\nUNIQUE no\nEND",
            // non-canonical integers describe() never emits
            "SEED 1_0\nSIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0 red *\nUNIQUE no\nEND",
            "SIZE +2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0 red *\nUNIQUE no\nEND",
            "SIZE 02 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0 red *\nUNIQUE no\nEND",
            // empty alphabets with ink
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS \nCOLORS \nROW 0: 0 red *\nUNIQUE no\nEND",
            // undeclared colour / symbol
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS blue\nROW 0: 0 red *\nUNIQUE no\nEND",
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS #\nCOLORS red\nROW 0: 0 red *\nUNIQUE no\nEND",
            // duplicated alphabet entries
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *,*\nCOLORS red\nROW 0: 0 red *\nUNIQUE no\nEND",
            // ROW x coordinate overflow: clean Err, never panic
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 99999999999999999999 red *\nUNIQUE no\nEND",
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0-99999999999999999999 red *\nUNIQUE no\nEND",
        ] {
            assert!(parse_description(text).is_err(), "{text:?}");
        }
        // Unconstrained symbol outside the palette still parses
        // (the palette is not a restriction in that mode).
        assert!(parse_description(
            "SIZE 2 2\nSHAPE line\nMODE unconstrained\nSYMBOLS #\nCOLORS red\nROW 0: 0 red *\nUNIQUE no\nEND"
        )
        .is_ok());
    }

    #[test]
    fn corrupt_rule_domains_and_contradictions_rejected() {
        // 2026-12-20 second audit: each of these previously
        // parsed/rendered as a different valid specification.
        for text in [
            // duplicated RULE directive
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0-1 red *\nRULE count target=color value=red n=2 op===\nRULE count target=color value=red n=2 op===\nUNIQUE no\nEND",
            // count rule contradicting its own drawing
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0-1 red *\nRULE count target=color value=red n=99 op===\nUNIQUE no\nEND",
            // missing UNIQUE silently defaulted to "no"
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0-1 red *\nEND",
            // leading zeros in ROW coordinates
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 00: 00-01 red *\nUNIQUE no\nEND",
            // rule parameters outside their documented domains
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0-1 red *\nRULE count target=color value=red n=abc op==\nUNIQUE no\nEND",
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0-1 red *\nRULE count target=color value=red n=2 op=banana\nUNIQUE no\nEND",
            "SIZE 2 2\nSHAPE line\nMODE constrained\nSYMBOLS *\nCOLORS red\nROW 0: 0-1 red *\nRULE symmetry axis=diagonal\nUNIQUE no\nEND",
        ] {
            assert!(parse_description(text).is_err(), "{text:?}");
        }
        // Duplicated/extra rule parameters are not silently
        // dropped or overwritten by describe().
        let mut task = tiny_task();
        task.rules = vec![Rule {
            kind: "count".into(),
            params: vec![
                ("target".into(), "color".into()),
                ("value".into(), "red".into()),
                ("n".into(), "2".into()),
                ("n".into(), "99".into()),
                ("op".into(), "==".into()),
                ("bogus".into(), "1".into()),
            ],
        }];
        let described = describe(&task);
        assert!(described.contains("n=2 n=99"), "{described}");
        assert!(described.contains("bogus=1"), "{described}");
        assert!(parse_description(&described).is_err());
        // An unknown op is not rendered as "At most".
        task.rules = vec![Rule {
            kind: "count".into(),
            params: vec![
                ("n".into(), "2".into()),
                ("op".into(), "banana".into()),
                ("target".into(), "color".into()),
                ("value".into(), "red".into()),
            ],
        }];
        assert!(prompt(&task).contains("Unknown rule"));
        assert!(!prompt(&task).contains("At most"));
    }
}
