//! Verification INSIDE the engine. Faithful port of
//! `engine/verify.py`.
//!
//! There is no separate verification component: given a task and a
//! model's answer, this module verifies rule satisfaction and
//! returns the result. The verification is exact: a perfect result
//! holds exactly when every rule is satisfied and the drawing is
//! the reference (ideal) drawing.
//!
//! WRITE: binary `verdict` (1.0 iff the drawing IS a correct
//! solution -- every rule satisfied, and on a UNIQUE task the
//! drawing is the ideal itself), economy `result`
//! (reference_size / actual_size capped at 1.0 among correct
//! solutions, else 0), closeness diagnostics (rules/contentful
//! rules/cells), TEST A / TEST B (100 / 0 / absent), and
//! content/form diagnostics (content-perfect but form-flawed still
//! has verdict 0.0; neither diagnostic ever turns a non-solution
//! into a pass). Float arithmetic order matches Python.
//!
//! READ: correct when the text matches the ideal exactly after
//! normalisation, or parses back into the same drawing and rules.
//! TASK/SEED lines are stripped from both sides before any
//! comparison (generator bookkeeping, not part of the answer).
//! The parse-back path needs `textgen::parse_description`; see
//! [`verify_read_with_parser`] for the wiring point and
//! [`verify_read`] for the exact-match core.
//!
//! Symbol format: [`parse_symbol_answer`] here is a faithful port
//! of `engine/textgen.parse_symbol_answer` (the parser verify
//! calls in Python), kept local so verify does not depend on the
//! textgen module's surface; the two must agree byte for byte.

use engine_core::blocks::{is_valid_token, Block, Drawing};
use engine_core::program::Task;
use engine_core::{json_str, py_repr_str, py_splitlines};
use engine_rules::rules::{check_rules, rule_has_witness, RuleResult, TEST_A_KINDS, TEST_B_KINDS};
use std::collections::BTreeSet;

/// The empty-cell marker in answer text.
pub const EMPTY_CELL: &str = ".";

/// Symbol-format colour codes (colour -> letter), identical to
/// `engine/textgen.COLOR_CODES`.
pub const COLOR_CODES_FALLBACK: [(&str, &str); 8] = [
    ("red", "R"),
    ("blue", "B"),
    ("green", "G"),
    ("yellow", "Y"),
    ("orange", "O"),
    ("purple", "P"),
    ("black", "X"),
    ("white", "W"),
];

// ---------------------------------------------------------------------------
// Answer text: parse / format (the canonical format lives here)
// ---------------------------------------------------------------------------

/// Parse a model's answer text into a Drawing. Total over
/// the answer text for positive `width`/`height` (task
/// dimensions; zero panics in `Drawing::new`, as Python's
/// `Drawing` raises): never panics on the text itself.
/// Malformed input yields a best-effort Drawing of the
/// right size plus form issues. `alphabet=None` means any valid
/// symbol token is allowed (unconstrained mode); colours are
/// always restricted to `colors`.
pub fn parse_answer_text(
    answer: &str,
    width: usize,
    height: usize,
    alphabet: Option<&[String]>,
    colors: &[String],
) -> (Drawing, Vec<String>) {
    let lines = py_splitlines(answer);
    parse_answer_lines(&lines, width, height, alphabet, colors)
}

/// [`parse_answer_text`] for an answer already split into lines
/// (Python accepts a list/tuple of lines too).
pub fn parse_answer_lines(
    raw_lines: &[String],
    width: usize,
    height: usize,
    alphabet: Option<&[String]>,
    colors: &[String],
) -> (Drawing, Vec<String>) {
    let mut issues: Vec<String> = Vec::new();
    let alphabet_set: Option<BTreeSet<&str>> =
        alphabet.map(|a| a.iter().map(|s| s.as_str()).collect());
    let colors_set: BTreeSet<&str> = colors.iter().map(|s| s.as_str()).collect();
    if raw_lines.len() != height {
        issues.push(format!(
            "answer has {} lines, expected {height}",
            raw_lines.len()
        ));
    }
    let mut grid: Vec<Vec<Option<Block>>> = vec![vec![None; width]; height];
    for (y, row) in grid.iter_mut().enumerate() {
        let line = raw_lines.get(y).map(|s| s.as_str()).unwrap_or("");
        let cells: Vec<&str> = if line.is_empty() {
            Vec::new()
        } else {
            line.split(',').collect()
        };
        if cells.len() != width {
            issues.push(format!(
                "line {y} has {} cells, expected {width}",
                cells.len()
            ));
        }
        for (x, cell) in row.iter_mut().enumerate() {
            let token = cells.get(x).map(|c| c.trim()).unwrap_or("");
            if token.is_empty() || token == EMPTY_CELL {
                continue;
            }
            let (color, symbol) = match token.split_once('=') {
                Some(pair) => pair,
                None => {
                    issues.push(format!(
                        "line {y} cell {x}: malformed cell {} (expected \
                         colour=symbol)",
                        py_repr_str(token)
                    ));
                    continue;
                }
            };
            if !colors_set.contains(color) {
                issues.push(format!(
                    "line {y} cell {x}: colour {} is not in the task colours",
                    py_repr_str(color)
                ));
                continue;
            }
            if let Some(set) = &alphabet_set {
                if !set.contains(symbol) {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} is not in the task \
                         alphabet",
                        py_repr_str(symbol)
                    ));
                    continue;
                }
            } else if !is_valid_token(symbol) {
                issues.push(format!(
                    "line {y} cell {x}: symbol {} is not a valid symbol token",
                    py_repr_str(symbol)
                ));
                continue;
            }
            // `try_new`, not `new`: a degenerate task vocabulary
            // (empty/forbidden colour or alphabet token) must
            // surface as a form issue, never a panic -- the
            // parser is total over the answer text. Valid
            // vocabularies are unaffected.
            match Block::try_new(x, y, color, symbol) {
                Ok(block) => *cell = Some(block),
                Err(e) => issues.push(format!("line {y} cell {x}: {e}")),
            }
        }
    }
    (Drawing::new(width, height, grid), issues)
}

/// Render a Drawing as canonical answer text (the exact inverse of
/// [`parse_answer_text`] for well-formed drawings).
pub fn format_drawing(drawing: &Drawing) -> Vec<String> {
    drawing.rows_as_text()
}

/// Parse a symbol-format answer (colour letter + symbol per cell,
/// `..` empty, no commas). Total over the answer text for
/// positive dimensions (see [`parse_answer_text`]). Faithful port of
/// `engine/textgen.parse_symbol_answer`: line length measured as
/// written (a trailing period is a form issue, first `2*width`
/// chars still parsed best-effort), lines beyond `height` counted
/// and not parsed, missing lines leave rows empty. `symbols=None`
/// allows any single valid symbol character (unconstrained).
pub fn parse_symbol_answer(
    answer: &str,
    width: usize,
    height: usize,
    colors: &[String],
    symbols: Option<&[String]>,
) -> (Drawing, Vec<String>) {
    let lines = py_splitlines(answer);
    parse_symbol_lines(&lines, width, height, colors, symbols)
}

/// [`parse_symbol_answer`] for pre-split lines.
pub fn parse_symbol_lines(
    raw_lines: &[String],
    width: usize,
    height: usize,
    colors: &[String],
    symbols: Option<&[String]>,
) -> (Drawing, Vec<String>) {
    let mut issues: Vec<String> = Vec::new();
    let colors_set: BTreeSet<&str> = colors.iter().map(|s| s.as_str()).collect();
    let symbols_set: Option<BTreeSet<&str>> =
        symbols.map(|s| s.iter().map(|v| v.as_str()).collect());
    if raw_lines.len() != height {
        issues.push(format!(
            "answer has {} lines, expected {height}",
            raw_lines.len()
        ));
    }
    let expected_length = 2 * width;
    let mut grid: Vec<Vec<Option<Block>>> = vec![vec![None; width]; height];
    for (y, row) in grid.iter_mut().enumerate() {
        let line = raw_lines.get(y).map(|s| s.as_str()).unwrap_or("");
        let chars: Vec<char> = line.chars().collect();
        if chars.len() != expected_length {
            if chars.len() == expected_length + 1 && line.ends_with('.') {
                issues.push(format!(
                    "line {y} has {} characters, expected {expected_length} \
                     (trailing period)",
                    chars.len()
                ));
            } else {
                issues.push(format!(
                    "line {y} has {} characters, expected {expected_length}",
                    chars.len()
                ));
            }
        }
        for x in 0..width.min(chars.len() / 2) {
            let pair: String = chars[2 * x..2 * x + 2].iter().collect();
            if pair == ".." {
                continue;
            }
            let letter = chars[2 * x];
            let symbol = chars[2 * x + 1];
            let color = COLOR_CODES_FALLBACK
                .iter()
                .find(|(_, code)| code.starts_with(letter))
                .map(|(color, _)| *color);
            let color = match color {
                Some(c) => c,
                None => {
                    issues.push(format!(
                        "line {y} cell {x}: unknown colour letter {}",
                        py_repr_str(&letter.to_string())
                    ));
                    continue;
                }
            };
            if !colors_set.contains(color) {
                issues.push(format!(
                    "line {y} cell {x}: colour letter {} ({color}) is not in \
                     the task colours",
                    py_repr_str(&letter.to_string())
                ));
                continue;
            }
            let symbol_str = symbol.to_string();
            if let Some(set) = &symbols_set {
                if !set.contains(symbol_str.as_str()) {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} is not in the task \
                         alphabet",
                        py_repr_str(&symbol_str)
                    ));
                    continue;
                }
            } else if symbol == '.' || !is_valid_token(&symbol_str) {
                issues.push(format!(
                    "line {y} cell {x}: symbol {} is not a valid symbol token",
                    py_repr_str(&symbol_str)
                ));
                continue;
            }
            // See `parse_answer_lines`: degenerate vocabularies
            // are form issues, never panics.
            match Block::try_new(x, y, color, symbol_str) {
                Ok(block) => row[x] = Some(block),
                Err(e) => issues.push(format!("line {y} cell {x}: {e}")),
            }
        }
    }
    (Drawing::new(width, height, grid), issues)
}

// ---------------------------------------------------------------------------
// Content / form diagnostics (alongside the verdict, never the verdict)
// ---------------------------------------------------------------------------

fn normalise_word_token(token: &str) -> String {
    let token = token.trim();
    if token.is_empty() {
        return EMPTY_CELL.to_string();
    }
    if token != EMPTY_CELL && token.contains('=') && token.ends_with('.') {
        return token[..token.len() - 1].to_string();
    }
    token.to_string()
}

fn word_answer_rows(answer_lines: &[String]) -> Vec<Option<Vec<String>>> {
    answer_lines
        .iter()
        .map(|line| {
            let cells: Vec<&str> = if line.is_empty() {
                Vec::new()
            } else {
                line.split(',').collect()
            };
            Some(cells.iter().map(|c| normalise_word_token(c)).collect())
        })
        .collect()
}

fn symbol_answer_rows(answer_lines: &[String], width: usize) -> Vec<Option<Vec<String>>> {
    answer_lines
        .iter()
        .map(|line| {
            let text = line.trim();
            let mut chars: Vec<char> = text.chars().collect();
            if chars.len() == 2 * width + 1 && text.ends_with('.') {
                chars.pop();
            }
            let mut tokens = Vec::new();
            let mut i = 0;
            while i + 1 < chars.len() {
                let pair: String = chars[i..i + 2].iter().collect();
                if pair == ".." {
                    tokens.push(EMPTY_CELL.to_string());
                } else if let Some((color, _)) = COLOR_CODES_FALLBACK
                    .iter()
                    .find(|(_, code)| code.starts_with(chars[i]))
                {
                    tokens.push(format!("{color}={}", chars[i + 1]));
                } else {
                    tokens.push(pair);
                }
                i += 2;
            }
            Some(tokens)
        })
        .collect()
}

fn row_content_matches(
    tokens: Option<&Vec<String>>,
    ideal_tokens: &[String],
    width: usize,
) -> usize {
    let tokens = match tokens {
        Some(t) => t,
        None => return 0,
    };
    if tokens.len() == width + 1 {
        // A width+1 row is read as a single duplicated cell: the
        // single deletion maximising matches is chosen.
        let mut best = 0;
        for i in 0..tokens.len() {
            let candidate: Vec<&String> = tokens
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, t)| t)
                .collect();
            let matches = candidate
                .iter()
                .enumerate()
                .filter(|(x, token)| *x < ideal_tokens.len() && **token == &ideal_tokens[*x])
                .count();
            if matches > best {
                best = matches;
            }
        }
        return best;
    }
    (0..tokens.len().min(width))
        .filter(|x| *x < ideal_tokens.len() && tokens[*x] == ideal_tokens[*x])
        .count()
}

/// (content_score, content_cells_matching, content_cells_total).
fn content_diagnostics(
    rows: &[Option<Vec<String>>],
    ideal: &Drawing,
    width: usize,
    height: usize,
) -> (f64, usize, usize) {
    let ideal_rows: Vec<Vec<String>> = format_drawing(ideal)
        .iter()
        .map(|line| line.split(',').map(|s| s.to_string()).collect())
        .collect();
    let total = width * height;
    let mut matching = 0;
    for y in 0..height {
        let tokens = rows.get(y).and_then(|r| r.as_ref());
        let ideal_tokens: &[String] = ideal_rows.get(y).map(|r| r.as_slice()).unwrap_or(&[]);
        matching += row_content_matches(tokens, ideal_tokens, width);
    }
    let score = if total > 0 {
        matching as f64 / total as f64
    } else {
        1.0
    };
    (score, matching, total)
}

fn word_row_clean(
    line: &str,
    width: usize,
    alphabet: Option<&[String]>,
    colors: &[String],
) -> bool {
    let cells: Vec<&str> = if line.is_empty() {
        Vec::new()
    } else {
        line.split(',').collect()
    };
    if cells.len() != width {
        return false;
    }
    let alphabet_set: Option<BTreeSet<&str>> =
        alphabet.map(|a| a.iter().map(|s| s.as_str()).collect());
    let colors_set: BTreeSet<&str> = colors.iter().map(|s| s.as_str()).collect();
    for raw in cells {
        let token = raw.trim();
        if token.is_empty() || token == EMPTY_CELL {
            continue;
        }
        let (color, symbol) = match token.split_once('=') {
            Some(pair) => pair,
            None => return false,
        };
        if !colors_set.contains(color) {
            return false;
        }
        if let Some(set) = &alphabet_set {
            if !set.contains(symbol) {
                return false;
            }
        } else if !is_valid_token(symbol) {
            return false;
        }
    }
    true
}

fn symbol_row_clean(
    line: &str,
    width: usize,
    colors: &[String],
    symbols: Option<&[String]>,
) -> bool {
    let chars: Vec<char> = line.chars().collect();
    if chars.len() != 2 * width {
        return false;
    }
    let allowed_letters: BTreeSet<char> = colors
        .iter()
        .filter_map(|color| {
            COLOR_CODES_FALLBACK
                .iter()
                .find(|(c, _)| c == color)
                .and_then(|(_, code)| code.chars().next())
        })
        .collect();
    let symbols_set: Option<BTreeSet<&str>> =
        symbols.map(|s| s.iter().map(|v| v.as_str()).collect());
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '.' && chars[i + 1] == '.' {
            i += 2;
            continue;
        }
        if !allowed_letters.contains(&chars[i]) {
            return false;
        }
        let symbol = chars[i + 1].to_string();
        if let Some(set) = &symbols_set {
            if !set.contains(symbol.as_str()) {
                return false;
            }
        } else if chars[i + 1] == '.' || !is_valid_token(&symbol) {
            return false;
        }
        i += 2;
    }
    true
}

/// Fraction of rows with no form issue, denominator
/// `max(height, n_answer_lines)`. 1.0 exactly when form is clean.
/// Python `_form_score`, including its issue-line attribution.
fn form_score(height: usize, n_answer_lines: usize, row_clean: &[bool], issues: &[String]) -> f64 {
    let denominator = height.max(n_answer_lines);
    if denominator == 0 {
        return 1.0;
    }
    let mut dirty: BTreeSet<usize> = (0..denominator)
        .filter(|&y| y >= height || y >= n_answer_lines || row_clean.get(y) != Some(&true))
        .collect();
    for issue in issues {
        if let Some(line_no) = issue_line_number(issue) {
            if line_no < denominator {
                dirty.insert(line_no);
            }
        }
    }
    if !issues.is_empty() && dirty.is_empty() {
        dirty.insert(0);
    }
    (denominator - dirty.len()) as f64 / denominator as f64
}

/// Python `_ISSUE_LINE_RE = \b(?:line|row)\s+(\d+)\b` (case-insensitive).
fn issue_line_number(issue: &str) -> Option<usize> {
    let lower = issue.to_lowercase();
    let bytes = lower.as_bytes();
    for word in ["line", "row"] {
        let mut start = 0;
        while let Some(pos) = lower[start..].find(word) {
            let pos = start + pos;
            let before_ok =
                pos == 0 || !(bytes[pos - 1] as char).is_alphanumeric() && bytes[pos - 1] != b'_';
            let after = pos + word.len();
            if before_ok && after < bytes.len() {
                let rest = &lower[after..];
                let rest = rest.trim_start_matches(|c: char| c.is_whitespace());
                if rest.len() < lower[after..].len() {
                    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
                    if !digits.is_empty() {
                        let end = after + (lower[after..].len() - rest.len()) + digits.len();
                        let boundary_ok = end >= bytes.len()
                            || !(bytes[end] as char).is_alphanumeric() && bytes[end] != b'_';
                        if boundary_ok {
                            return digits.parse().ok();
                        }
                    }
                }
            }
            start = pos + word.len();
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Results
// ---------------------------------------------------------------------------

/// Render a float for JSON: finite values keep their exact
/// `Display` form; non-finite values (corrupt fields) become
/// `null`, never a bare `NaN`/`inf` token (2026-12-20 audit).
fn json_f64(x: f64) -> String {
    if x.is_finite() {
        format!("{x}")
    } else {
        "null".to_string()
    }
}

/// The WRITE item result for one answer. Field meanings exactly as
/// Python `WriteResult` (see module docs).
#[derive(Clone, Debug, PartialEq)]
pub struct WriteResult {
    /// Result record.
    pub result: f64,
    /// Whether all rules are satisfied.
    pub all_satisfied: bool,
    /// First test record.
    pub test_a: Option<f64>,
    /// Second test record.
    pub test_b: Option<f64>,
    /// Per-rule results.
    pub rule_results: Vec<RuleResult>,
    /// Form issues found in the answer.
    pub form_issues: Vec<String>,
    /// Filled-cell count.
    pub n_filled: usize,
    /// Reference size.
    pub reference_size: usize,
    /// Binary verdict: 1.0 iff fully correct, else 0.0.
    pub verdict: f64,
    /// Rules satisfied.
    pub rules_satisfied: usize,
    /// Total rules.
    pub rules_total: usize,
    /// Contentful rules satisfied.
    pub contentful_rules_satisfied: usize,
    /// Cells matching the ideal.
    pub cells_matching: usize,
    /// Total cells.
    pub cells_total: usize,
    /// Content score in [0, 1].
    pub content_score: f64,
    /// Content cells matching.
    pub content_cells_matching: usize,
    /// Total content cells.
    pub content_cells_total: usize,
    /// Form score in [0, 1].
    pub form_score: f64,
    /// Form issue count.
    pub form_issue_count: usize,
}

impl WriteResult {
    /// Whether the result is perfect.
    pub fn perfect(&self) -> bool {
        self.result == 1.0
    }

    /// True iff the binary verdict is 1.0.
    pub fn solved(&self) -> bool {
        self.verdict == 1.0
    }

    /// Mismatched cells / total cells vs the ideal, after form
    /// normalisation.
    pub fn content_error_rate(&self) -> f64 {
        if self.content_cells_total == 0 {
            return 0.0;
        }
        1.0 - self.content_cells_matching as f64 / self.content_cells_total as f64
    }

    /// Form error rate.
    pub fn form_error_rate(&self) -> f64 {
        1.0 - self.form_score
    }

    /// Fraction of rules satisfied.
    pub fn rules_satisfied_fraction(&self) -> f64 {
        if self.rules_total == 0 {
            return 0.0;
        }
        self.rules_satisfied as f64 / self.rules_total as f64
    }

    /// Fraction of contentful rules satisfied.
    pub fn contentful_rules_fraction(&self) -> f64 {
        if self.rules_total == 0 {
            return 0.0;
        }
        self.contentful_rules_satisfied as f64 / self.rules_total as f64
    }

    /// Ordering key, larger = closer: verdict, content cells
    /// matching, contentful rules satisfied, fewer form issues.
    pub fn closeness_key(&self) -> (f64, i64, i64, i64) {
        (
            self.verdict,
            self.content_cells_matching as i64,
            self.contentful_rules_satisfied as i64,
            -(self.form_issue_count as i64),
        )
    }

    /// Python `to_dict()` as a JSON string, same keys, same order.
    pub fn to_json(&self) -> String {
        let opt = |v: Option<f64>| match v {
            Some(x) => json_f64(x),
            None => "null".to_string(),
        };
        let form_issues: Vec<String> = self.form_issues.iter().map(|s| json_str(s)).collect();
        let rules: Vec<String> = self
            .rule_results
            .iter()
            .map(|r| {
                format!(
                    "{{\"rule_id\": {}, \"rule_kind\": {}, \"satisfied\": {}, \
                     \"evidence\": {}}}",
                    json_str(&r.rule_id),
                    json_str(&r.rule_kind),
                    r.satisfied,
                    json_str(&r.evidence)
                )
            })
            .collect();
        let key = self.closeness_key();
        format!(
            "{{\"result\": {}, \"verdict\": {}, \"all_satisfied\": {}, \
             \"test_a\": {}, \"test_b\": {}, \"form_issues\": [{}], \
             \"n_filled\": {}, \"reference_size\": {}, \
             \"rules_satisfied\": {}, \"rules_total\": {}, \
             \"contentful_rules_satisfied\": {}, \"cells_matching\": {}, \
             \"cells_total\": {}, \"content_score\": {}, \
             \"content_cells_matching\": {}, \"content_cells_total\": {}, \
             \"form_score\": {}, \"form_issue_count\": {}, \
             \"content_error_rate\": {}, \"form_error_rate\": {}, \
             \"rules_satisfied_fraction\": {}, \
             \"contentful_rules_fraction\": {}, \
             \"closeness_key\": [{}, {}, {}, {}], \"rules\": [{}]}}",
            json_f64(self.result),
            json_f64(self.verdict),
            self.all_satisfied,
            opt(self.test_a),
            opt(self.test_b),
            form_issues.join(", "),
            self.n_filled,
            self.reference_size,
            self.rules_satisfied,
            self.rules_total,
            self.contentful_rules_satisfied,
            self.cells_matching,
            self.cells_total,
            json_f64(self.content_score),
            self.content_cells_matching,
            self.content_cells_total,
            json_f64(self.form_score),
            self.form_issue_count,
            json_f64(self.content_error_rate()),
            json_f64(self.form_error_rate()),
            json_f64(self.rules_satisfied_fraction()),
            json_f64(self.contentful_rules_fraction()),
            json_f64(key.0),
            key.1,
            key.2,
            key.3,
            rules.join(", ")
        )
    }
}

/// The READ item result for one answer.
#[derive(Clone, Debug, PartialEq)]
pub struct ReadResult {
    /// Result record.
    pub result: f64,
    /// Whether the answer is correct.
    pub correct: bool,
    /// Issues found.
    pub issues: Vec<String>,
    /// Reference length.
    pub reference_length: usize,
    /// Model answer length.
    pub model_length: usize,
    /// Relative economy, reported separately from correctness:
    /// canonical_length / model_length capped at 1.0 (0 if wrong).
    pub economy: f64,
    /// Shortest engine-constructed description length (relative
    /// reference, not a proven absolute minimum).
    pub canonical_length: usize,
}

impl ReadResult {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let issues: Vec<String> = self.issues.iter().map(|s| json_str(s)).collect();
        format!(
            "{{\"result\": {}, \"correct\": {}, \"issues\": [{}], \
             \"reference_length\": {}, \"model_length\": {}, \
             \"economy\": {}, \"canonical_length\": {}}}",
            json_f64(self.result),
            self.correct,
            issues.join(", "),
            self.reference_length,
            self.model_length,
            json_f64(self.economy),
            self.canonical_length
        )
    }
}

// ---------------------------------------------------------------------------
// TEST A / TEST B partition
// ---------------------------------------------------------------------------

/// One entry in a TEST A/B partition.
#[derive(Clone, Debug, PartialEq)]
pub struct TestEntry {
    /// Rule id.
    pub rule_id: String,
    /// Rule kind.
    pub rule_kind: String,
    /// Whether the rule is satisfied.
    pub satisfied: bool,
}

/// Python `test_a_b` return dict as a struct.
#[derive(Clone, Debug, PartialEq)]
pub struct TestAB {
    /// First test record.
    pub test_a: Option<f64>,
    /// Second test record.
    pub test_b: Option<f64>,
    /// Rules of the first task.
    pub a_rules: Vec<TestEntry>,
    /// Rules of the second task.
    pub b_rules: Vec<TestEntry>,
    /// Unclassified rules.
    pub unclassified_rules: Vec<TestEntry>,
}

/// Partition per-rule results into TEST A / TEST B: each 100.0
/// (every rule in its partition satisfied), 0.0 (at least one
/// failed), or None (partition has no rules). Unknown kinds are
/// reported as unclassified, never silently dropped.
pub fn test_a_b(rule_results: &[RuleResult]) -> TestAB {
    let mut a_rules = Vec::new();
    let mut b_rules = Vec::new();
    let mut unclassified = Vec::new();
    for r in rule_results {
        let entry = TestEntry {
            rule_id: r.rule_id.clone(),
            rule_kind: r.rule_kind.clone(),
            satisfied: r.satisfied,
        };
        if TEST_A_KINDS.contains(&r.rule_kind.as_str()) {
            a_rules.push(entry);
        } else if TEST_B_KINDS.contains(&r.rule_kind.as_str()) {
            b_rules.push(entry);
        } else {
            unclassified.push(entry);
        }
    }
    let partition = |entries: &[TestEntry]| -> Option<f64> {
        if entries.is_empty() {
            None
        } else if entries.iter().all(|e| e.satisfied) {
            Some(100.0)
        } else {
            Some(0.0)
        }
    };
    TestAB {
        test_a: partition(&a_rules),
        test_b: partition(&b_rules),
        a_rules,
        b_rules,
        unclassified_rules: unclassified,
    }
}

// ---------------------------------------------------------------------------
// Ranking: solves first, closeness as tie-break
// ---------------------------------------------------------------------------

/// One model's aggregate over a task set (Python `ModelRank`).
#[derive(Clone, Debug, PartialEq)]
pub struct ModelRank {
    /// Model name.
    pub model: String,
    /// Solves.
    pub solves: usize,
    /// Rules satisfied.
    pub rules_satisfied: usize,
    /// Contentful rules satisfied.
    pub contentful_rules_satisfied: usize,
    /// Cells matching the ideal.
    pub cells_matching: usize,
    /// Tasks.
    pub tasks: usize,
    /// Mean content error rate.
    pub mean_content_error_rate: f64,
    /// Mean form error rate.
    pub mean_form_error_rate: f64,
}

/// Rank models by their WRITE results over one task set: solves
/// first, then CONTENTFUL rules satisfied, then cells matching,
/// then model name. Raw rules satisfied is NEVER the tie-break.
pub fn rank_models(results_by_model: &[(String, Vec<WriteResult>)]) -> Vec<ModelRank> {
    let mut ranks: Vec<ModelRank> = results_by_model
        .iter()
        .map(|(model, results)| {
            let n = results.len();
            ModelRank {
                model: model.clone(),
                solves: results.iter().filter(|r| r.verdict == 1.0).count(),
                rules_satisfied: results.iter().map(|r| r.rules_satisfied).sum(),
                contentful_rules_satisfied: results
                    .iter()
                    .map(|r| r.contentful_rules_satisfied)
                    .sum(),
                cells_matching: results.iter().map(|r| r.cells_matching).sum(),
                tasks: n,
                mean_content_error_rate: if n > 0 {
                    results.iter().map(|r| r.content_error_rate()).sum::<f64>() / n as f64
                } else {
                    0.0
                },
                mean_form_error_rate: if n > 0 {
                    results.iter().map(|r| r.form_error_rate()).sum::<f64>() / n as f64
                } else {
                    0.0
                },
            }
        })
        .collect();
    ranks.sort_by(|a, b| {
        b.solves
            .cmp(&a.solves)
            .then(
                b.contentful_rules_satisfied
                    .cmp(&a.contentful_rules_satisfied),
            )
            .then(b.cells_matching.cmp(&a.cells_matching))
            .then(a.model.cmp(&b.model))
    });
    ranks
}

// ---------------------------------------------------------------------------
// Never asks without an ideal answer
// ---------------------------------------------------------------------------

/// The gate the generator runs before issuing a task. Errors
/// (Python raises `IncompleteTask`) when the task has no ideal text
/// or no rules, or when the ideal drawing does not itself verify
/// perfectly. Returns the ideal drawing's verification otherwise.
pub fn validate_task_complete(task: &Task) -> Result<WriteResult, String> {
    if task.description.trim().is_empty() {
        return Err("task carries no ideal text".into());
    }
    if task.rules.is_empty() {
        return Err("task carries no rules".into());
    }
    let result = verify_drawing(task, &task.ideal);
    if !result.perfect() {
        let bad: Vec<String> = result
            .rule_results
            .iter()
            .filter(|r| !r.satisfied)
            .map(|r| format!("{}: {}", r.rule_id, r.evidence))
            .collect();
        return Err(format!(
            "ideal drawing does not verify perfectly: {}",
            bad.join("; ")
        ));
    }
    Ok(result)
}

// ---------------------------------------------------------------------------
// WRITE verification
// ---------------------------------------------------------------------------

/// Verify a Drawing against a task's rules. The drawing is assumed
/// well-formed; form is checked by [`verify_answer`] instead.
pub fn verify_drawing(task: &Task, drawing: &Drawing) -> WriteResult {
    let rules = &task.rules;
    let ideal = &task.ideal;
    let reference_size = ideal.n_filled();
    let results = check_rules(rules, drawing);
    let all_satisfied = results.iter().all(|r| r.satisfied);
    let partition = test_a_b(&results);
    let rules_satisfied = results.iter().filter(|r| r.satisfied).count();
    let contentful_satisfied = rules
        .iter()
        .zip(results.iter())
        .filter(|(rule, rr)| rr.satisfied && rule_has_witness(rule, drawing))
        .count();
    let cells_total = ideal.width * ideal.height;
    let mut cells_matching: usize = 0;
    for y in 0..ideal.height {
        for x in 0..ideal.width {
            // `get`, not indexing: a hand-constructed drawing or
            // ideal whose `cells` shape disagrees with its
            // `width`/`height` (public fields) mismatches the
            // missing cells instead of panicking. A match needs
            // both cells present and equal.
            let drawn = drawing.cells.get(y).and_then(|row| row.get(x));
            let wanted = ideal.cells.get(y).and_then(|row| row.get(x));
            if x < drawing.width && y < drawing.height && drawn.is_some() && drawn == wanted {
                cells_matching += 1;
            }
        }
    }
    // Ink outside the ideal rectangle (a drawing larger than
    // the ideal) is content the ideal does not have: each such
    // filled cell cancels one matching cell, so content never
    // reads perfect while extra ink exists anywhere in the
    // drawing. Answer-text paths always parse to the task
    // dimensions, so this only tightens hand-built drawings.
    let extra_ink = drawing
        .cells
        .iter()
        .enumerate()
        .flat_map(|(y, row)| row.iter().enumerate().map(move |(x, cell)| (x, y, cell)))
        .filter(|(x, y, cell)| cell.is_some() && (*x >= ideal.width || *y >= ideal.height))
        .count();
    let cells_matching = cells_matching.saturating_sub(extra_ink);
    let is_unique = task.unique;
    // Audit 2026-12-20: a degenerate task (no rules, or an
    // empty ideal) previously scored verdict/result 1.0 —
    // `all_satisfied` is vacuously true over zero rules, so
    // any drawing "solved" a rule-less task and the empty
    // drawing "solved" an empty-ideal one. Admission gates
    // reject such tasks, but the scorer itself must never
    // mint a pass for them: no rules or no ideal ink, no
    // verdict, whatever the drawing.
    let degenerate = rules.is_empty() || reference_size == 0;
    let verdict_value = if !degenerate && all_satisfied && !(is_unique && drawing != ideal) {
        1.0
    } else {
        0.0
    };
    let mut form_issues: Vec<String> = Vec::new();
    if degenerate {
        form_issues
            .push("degenerate task: no rules or empty ideal; no drawing can solve it".into());
    }
    let mut result_value = if !degenerate && all_satisfied {
        let actual_size = drawing.n_filled();
        if actual_size == 0 {
            if reference_size > 0 {
                0.0
            } else {
                1.0
            }
        } else {
            // Capped at 1.0: the reference is the best KNOWN valid
            // drawing, not a proven minimum.
            (reference_size as f64 / actual_size as f64).min(1.0)
        }
    } else {
        0.0
    };
    if all_satisfied && is_unique && drawing != ideal {
        result_value = 0.0;
        form_issues.push(
            "unique task: drawing satisfies every rule but is not the \
             unique ideal drawing (uniqueness claim broken)"
                .into(),
        );
    }
    // The count must agree with the list: a uniqueness issue
    // with count 0 read as exact-ideal in the scoring layer
    // (full relative grade for a non-ideal drawing).
    let form_issue_count = form_issues.len();
    WriteResult {
        result: result_value,
        verdict: verdict_value,
        all_satisfied,
        test_a: partition.test_a,
        test_b: partition.test_b,
        rule_results: results,
        form_issues,
        n_filled: drawing.n_filled(),
        reference_size,
        rules_satisfied,
        rules_total: rules.len(),
        contentful_rules_satisfied: contentful_satisfied,
        cells_matching,
        cells_total,
        content_score: if cells_total > 0 {
            cells_matching as f64 / cells_total as f64
        } else {
            1.0
        },
        content_cells_matching: cells_matching,
        content_cells_total: cells_total,
        form_score: 1.0,
        form_issue_count,
    }
}

/// Verify a model's raw answer text against a task. `format` is
/// `"word"` (canonical `colour=symbol`) or `"symbol"` (colour
/// letter + symbol per cell). A form failure gives 0 overall and 0
/// on both tests that exist; per-rule diagnostics are still
/// recorded on the best-effort reading. Panics on an unknown format
/// (Python raises `ValueError`).
pub fn verify_answer(task: &Task, answer: &str, format: &str) -> WriteResult {
    let lines = py_splitlines(answer);
    verify_answer_lines(task, &lines, format)
}

/// Parsed answer: drawing, form issues, answer rows, per-row clean flags.
type ParsedAnswer = (Drawing, Vec<String>, Vec<Option<Vec<String>>>, Vec<bool>);

/// [`verify_answer`] for an answer already split into lines.
pub fn verify_answer_lines(task: &Task, lines: &[String], format: &str) -> WriteResult {
    if format != "word" && format != "symbol" {
        panic!(
            "unknown answer format {} (expected 'word' or 'symbol')",
            py_repr_str(format)
        );
    }
    // Declared line-whitespace equivalence (2026-12-21): blank
    // lines and leading/trailing whitespace are a form defect,
    // never a verdict zero. Normalize before parsing; record
    // the defect in form after the verdict is decided.
    let expected_chars = if format == "symbol" {
        2 * task.width
    } else {
        usize::MAX
    };
    let normalized: Vec<String> = lines
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let t = l.trim();
            if format == "word"
                || (l.chars().count() > expected_chars && t.chars().count() == expected_chars)
            {
                t.to_string()
            } else {
                l.clone()
            }
        })
        .collect();
    let whitespace_defect =
        normalized.len() != lines.len() || normalized.iter().zip(lines.iter()).any(|(a, b)| a != b);
    let lines: &[String] = &normalized;
    let (width, height) = (task.width, task.height);
    let colors = &task.allowed_colors;
    let unconstrained = task.symbol_mode == "unconstrained";
    let (drawing, issues, rows, row_clean): ParsedAnswer;
    if format == "symbol" {
        let symbols: Option<&[String]> = if unconstrained {
            None
        } else {
            Some(&task.allowed_symbols)
        };
        let parsed = parse_symbol_lines(lines, width, height, colors, symbols);
        drawing = parsed.0;
        issues = parsed.1;
        rows = symbol_answer_rows(lines, width);
        row_clean = lines
            .iter()
            .map(|line| symbol_row_clean(line, width, colors, symbols))
            .collect();
    } else {
        let alphabet: Option<&[String]> = if unconstrained {
            None
        } else {
            Some(&task.allowed_symbols)
        };
        let parsed = parse_answer_lines(lines, width, height, alphabet, colors);
        drawing = parsed.0;
        issues = parsed.1;
        rows = word_answer_rows(lines);
        row_clean = lines
            .iter()
            .map(|line| word_row_clean(line, width, alphabet, colors))
            .collect();
    }
    let n_answer_lines = lines.len();
    let mut result = verify_drawing(task, &drawing);
    let (content_score, content_matching, content_total) =
        content_diagnostics(&rows, &task.ideal, width, height);
    result.content_score = content_score;
    result.content_cells_matching = content_matching;
    result.content_cells_total = content_total;
    result.form_score = form_score(height, n_answer_lines, &row_clean, &issues);
    if !issues.is_empty() {
        let mut all_issues = issues;
        all_issues.extend(result.form_issues.iter().cloned());
        result.form_issues = all_issues;
        result.result = 0.0;
        result.verdict = 0.0;
        if result.test_a.is_some() {
            result.test_a = Some(0.0);
        }
        if result.test_b.is_some() {
            result.test_b = Some(0.0);
        }
    }
    if whitespace_defect && result.verdict == 1.0 {
        result.form_score = result.form_score.min(0.99);
        result
            .form_issues
            .push("blank lines or edge whitespace (form defect only)".to_string());
    }
    // Count agrees with the list, including a uniqueness issue
    // on a cleanly parsed answer (previously count 0 there).
    result.form_issue_count = result.form_issues.len();
    result
}

// ---------------------------------------------------------------------------
// READ verification
// ---------------------------------------------------------------------------

/// Remove the TASK and SEED bookkeeping lines from a canonical
/// description (identical to `engine/textgen.strip_task_seed_lines`).
pub fn strip_task_seed_lines(text: &str) -> String {
    let lines: Vec<String> = py_splitlines(text)
        .into_iter()
        .filter(|ln| {
            let stripped = ln.trim();
            !(stripped.starts_with("TASK ") || stripped.starts_with("SEED "))
        })
        .collect();
    if lines.is_empty() {
        String::new()
    } else {
        format!("{}\n", lines.join("\n"))
    }
}

/// Normalise a description text for comparison: strip each line,
/// drop blank lines, collapse internal whitespace.
pub fn normalise_text(text: &str) -> String {
    py_splitlines(text)
        .iter()
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .filter(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}

fn line_issues(ideal_lines: &[&str], model_lines: &[&str]) -> Vec<String> {
    let mut issues = Vec::new();
    let n = ideal_lines.len().max(model_lines.len());
    for i in 0..n {
        match (ideal_lines.get(i), model_lines.get(i)) {
            (None, Some(model)) => issues.push(format!("extra line {i}: {}", py_repr_str(model))),
            (Some(ideal), None) => issues.push(format!("missing line {i}: {}", py_repr_str(ideal))),
            (Some(ideal), Some(model)) if ideal != model => issues.push(format!(
                "line {i} differs: expected {}, got {}",
                py_repr_str(ideal),
                py_repr_str(model)
            )),
            _ => {}
        }
    }
    issues
}

/// Verify a READ answer with semantic acceptance: `parse`
/// regenerates a drawing from the model text (taught relative
/// format or old canonical language, wired by the caller in
/// engine-text); if it equals the ideal drawing the answer is
/// CORRECT whatever its wording. `canonical_length` is the
/// shortest engine-constructed description length; economy =
/// min(1, canonical_length / model_length) is reported
/// separately from correctness (result is 1.0 iff correct).
pub fn verify_read_with_parser<F>(
    task: &Task,
    model_text: &str,
    canonical_length: usize,
    parse: F,
) -> ReadResult
where
    F: FnOnce(&str) -> Option<Drawing>,
{
    let ideal = strip_task_seed_lines(&task.description);
    let ideal_norm = normalise_text(&ideal);
    let model_raw = strip_task_seed_lines(model_text);
    let model_norm = normalise_text(&model_raw);
    let reference_length = ideal_norm.chars().count();
    let model_length = model_norm.chars().count();
    let economy = if model_length == 0 {
        0.0
    } else {
        (canonical_length as f64 / model_length as f64).min(1.0)
    };
    // Audit 2026-12-20: an empty ideal text (empty
    // description, or TASK/SEED bookkeeping only) made the
    // empty answer "correct" by empty==empty, even with a
    // non-empty ideal drawing — the semantic wrapper guarded
    // only the empty-ideal case. Nothing described, nothing
    // read: an empty reference can never be matched, and an
    // empty model text can never regenerate a drawing.
    let correct = !ideal_norm.is_empty()
        && !model_norm.is_empty()
        && (model_norm == ideal_norm
            || parse(&model_raw).map(|d| d == task.ideal).unwrap_or(false));
    if correct {
        return ReadResult {
            result: 1.0,
            correct: true,
            issues: vec![],
            reference_length,
            model_length,
            economy,
            canonical_length,
        };
    }
    let ideal_lines: Vec<&str> = ideal_norm.split('\n').collect();
    let model_lines: Vec<&str> = model_norm.split('\n').collect();
    let mut issues = line_issues(&ideal_lines, &model_lines);
    if ideal_norm.is_empty() {
        issues.push("ideal description is empty; nothing to read".into());
    }
    if model_norm.is_empty() {
        issues.push("model description is empty".into());
    }
    ReadResult {
        result: 0.0,
        correct: false,
        issues,
        reference_length,
        model_length,
        economy: 0.0,
        canonical_length,
    }
}

/// Verify a READ answer: exact-match core. The semantic path is
/// [`verify_read_with_parser`] wired in engine-text
/// (`verify_read_semantic`); unwired, a reworded-but-correct
/// description scores 0 here -- stated, not hidden.
pub fn verify_read(task: &Task, model_text: &str) -> ReadResult {
    let reference = normalise_text(&strip_task_seed_lines(&task.description))
        .chars()
        .count();
    verify_read_with_parser(task, model_text, reference, |_| None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_core::program::Rule;

    fn task(unique: bool) -> Task {
        let ideal = Drawing::from_cells(
            3,
            2,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(2, 0, "red", "*"),
                Block::new(1, 1, "blue", "#"),
            ],
        );
        let mut t = Task::new(
            "t1",
            7,
            3,
            2,
            "irregular",
            "constrained",
            vec!["*".into(), "#".into()],
            vec!["red".into(), "blue".into()],
            vec![
                Rule::from_pairs(
                    "count",
                    &[
                        ("target", "color"),
                        ("value", "red"),
                        ("n", "2"),
                        ("op", "=="),
                    ],
                ),
                Rule::from_pairs("symmetry", &[("axis", "vertical")]),
            ],
            ideal,
        );
        t.unique = unique;
        t.description = "TASK t1\nSEED 7\nSIZE 3 2\nSHAPE irregular\nEND\n".into();
        t
    }

    #[test]
    fn parse_and_format_round_trip() {
        let t = task(false);
        let lines = format_drawing(&t.ideal);
        assert_eq!(lines, ["red=*,.,red=*", ".,blue=#,."]);
        let (drawing, issues) = parse_answer_text(
            &lines.join("\n"),
            3,
            2,
            Some(&t.allowed_symbols),
            &t.allowed_colors,
        );
        assert!(issues.is_empty(), "{issues:?}");
        assert_eq!(drawing, t.ideal);
        let (_, issues) = parse_answer_text("red=*,bogus", 3, 2, None, &t.allowed_colors);
        assert!(!issues.is_empty());
    }

    #[test]
    fn verdict_economy_and_tests() {
        let t = task(false);
        let perfect = verify_answer(&t, "red=*,.,red=*\n.,blue=#,.", "word");
        assert_eq!(perfect.verdict, 1.0);
        assert_eq!(perfect.result, 1.0);
        assert_eq!(perfect.test_a, Some(100.0));
        assert_eq!(perfect.test_b, Some(100.0));
        assert_eq!(perfect.content_score, 1.0);
        assert_eq!(perfect.form_score, 1.0);
        assert!(perfect.solved() && perfect.perfect());

        // Wrong cells: verdict 0, diagnostics separate closeness.
        let wrong = verify_answer(&t, "red=*,.,.\n.,blue=#,.", "word");
        assert_eq!(wrong.verdict, 0.0);
        assert_eq!(wrong.result, 0.0);
        assert_eq!(wrong.cells_matching, 5);
        assert_eq!(wrong.rules_satisfied, 0); // count and symmetry both fail
        assert_eq!(wrong.test_b, Some(0.0));

        // Content-perfect but form-flawed (trailing period):
        // verdict 0, content 1.0, form < 1.
        let slipped = verify_answer(&t, "red=*,.,red=*.\n.,blue=#,.", "word");
        assert_eq!(slipped.verdict, 0.0);
        assert_eq!(slipped.content_score, 1.0);
        assert_eq!(slipped.content_error_rate(), 0.0);
        assert!(slipped.form_score < 1.0);
        assert_eq!(slipped.test_a, Some(0.0));

        // Duplicated cell row: content reads best single deletion.
        let dup = verify_answer(&t, "red=*,red=*,.,red=*\n.,blue=#,.", "word");
        assert_eq!(dup.verdict, 0.0);
        assert_eq!(dup.content_cells_matching, 6);

        // Symbol format perfect answer.
        let sym = verify_answer(&t, "R*..R*\n..B#..", "symbol");
        assert_eq!(sym.verdict, 1.0, "{:?}", sym.form_issues);
        assert_eq!(sym.content_score, 1.0);
    }

    #[test]
    fn unique_guard_and_ranking() {
        // Non-unique task: a longer rule-satisfying drawing solves
        // with economy < 1. Unique task: same drawing scores 0.
        let longer = Drawing::from_cells(
            3,
            2,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(2, 0, "red", "*"),
                Block::new(1, 0, "blue", "#"),
                Block::new(1, 1, "blue", "#"),
            ],
        );
        let open = verify_drawing(&task(false), &longer);
        assert_eq!(open.verdict, 1.0);
        assert_eq!(open.result, 3.0 / 4.0);
        let guarded = verify_drawing(&task(true), &longer);
        assert_eq!(guarded.verdict, 0.0);
        assert_eq!(guarded.result, 0.0);
        assert!(guarded
            .form_issues
            .iter()
            .any(|i| i.contains("uniqueness claim broken")));

        let ranks = rank_models(&[
            (
                "weak".into(),
                vec![verify_drawing(&task(false), &Drawing::empty(3, 2))],
            ),
            ("strong".into(), vec![open]),
        ]);
        assert_eq!(ranks[0].model, "strong");
        assert_eq!(ranks[0].solves, 1);
    }

    #[test]
    fn unknown_ink_inside_grid_counts_as_content() {
        // Unknown symbol/colour/malformed ink on a background
        // cell or over ideal ink: one content mismatch each,
        // verdict 0, in both formats. (Out-of-grid extra
        // rows/columns stay form-only, the established
        // convention pinned in parser_correspondence.rs.)
        let t = task(true);
        for answer in [
            "red=*,red=€,red=*\n.,blue=#,.",  // unknown symbol, background
            "red=*,pink=*,red=*\n.,blue=#,.", // unknown colour, background
            "red=*,€,red=*\n.,blue=#,.",      // malformed, background
            "red=€,.,red=*\n.,blue=#,.",      // unknown symbol over ink
            "red=*,red=.,red=*\n.,blue=#,.",  // '.' as symbol, background
        ] {
            let r = verify_answer(&t, answer, "word");
            assert_eq!(r.verdict, 0.0, "{answer:?}");
            assert_eq!(r.content_cells_matching, 5, "{answer:?}");
            assert_eq!(r.content_cells_total, 6, "{answer:?}");
            assert!(r.form_issue_count >= 1, "{answer:?}");
            assert_eq!(r.form_issue_count, r.form_issues.len(), "{answer:?}");
        }
        for answer in [
            "R*R€R*\n..B#..", // unknown symbol, background
            "R*€€R*\n..B#..", // unknown colour letter, background
            "R€..R*\n..B#..", // unknown symbol over ink
            "R*R.R*\n..B#..", // '.' as symbol, background
        ] {
            let r = verify_answer(&t, answer, "symbol");
            assert_eq!(r.verdict, 0.0, "{answer:?}");
            assert_eq!(r.content_cells_matching, 5, "{answer:?}");
            assert_eq!(r.form_issue_count, r.form_issues.len(), "{answer:?}");
        }
        // Out-of-grid ink: form issue, content unchanged
        // (pinned convention, stated not hidden).
        for answer in [
            "red=*,.,red=*,€\n.,blue=#,.",
            "red=*,.,red=*\n.,blue=#,.\n€,€,€",
        ] {
            let r = verify_answer(&t, answer, "word");
            assert_eq!(r.verdict, 0.0, "{answer:?}");
            assert_eq!(r.content_cells_matching, 6, "{answer:?}");
            assert!(r.form_issue_count >= 1, "{answer:?}");
        }
    }

    #[test]
    fn bigger_drawing_extra_ink_not_content_perfect() {
        // Drawing larger than the ideal, rules satisfied,
        // unique task, unknown ink outside the ideal
        // rectangle: verdict 0, content discounted per extra
        // ink cell, uniqueness issue counted. Previously
        // content read 6/6 with form_issue_count 0, which the
        // scoring layer read as exact-ideal (full grade).
        let mut t = task(true);
        t.rules = vec![Rule::from_pairs(
            "count",
            &[
                ("target", "color"),
                ("value", "red"),
                ("n", "2"),
                ("op", "=="),
            ],
        )];
        let bigger = Drawing::from_cells(
            4,
            2,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(2, 0, "red", "*"),
                Block::new(1, 1, "blue", "#"),
                Block::new(3, 0, "blue", "€"),
                Block::new(3, 1, "blue", "€"),
            ],
        );
        let r = verify_drawing(&t, &bigger);
        assert_eq!(r.verdict, 0.0);
        assert_eq!(r.content_cells_matching, 4); // 6 - 2 extra ink
        assert_eq!(r.cells_matching, 4);
        assert_eq!(r.form_issue_count, 1);
        assert_eq!(r.form_issue_count, r.form_issues.len());
        // Empty extra column: no content discount, but the
        // uniqueness issue is still counted.
        let wider_empty = Drawing::from_cells(
            4,
            2,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(2, 0, "red", "*"),
                Block::new(1, 1, "blue", "#"),
            ],
        );
        let r = verify_drawing(&t, &wider_empty);
        assert_eq!(r.verdict, 0.0);
        assert_eq!(r.content_cells_matching, 6);
        assert_eq!(r.form_issue_count, 1);
        // Cleanly parsed non-ideal on a unique task: count
        // includes the uniqueness issue.
        let r = verify_answer(&t, "red=*,blue=#,red=*\n.,blue=#,.", "word");
        assert_eq!(r.verdict, 0.0);
        assert_eq!(r.form_issue_count, 1);
        assert_eq!(r.form_issue_count, r.form_issues.len());
    }

    #[test]
    fn inconsistent_hand_built_drawings_do_not_panic() {
        // `cells` shape disagreeing with width/height on either
        // side: mismatches, verdict 0, no index panic. A
        // corrupt-token ideal (struct literal) likewise.
        let t = task(true);
        let short = Drawing {
            width: 3,
            height: 2,
            cells: vec![vec![None]],
        };
        let r = verify_drawing(&t, &short);
        assert_eq!(r.verdict, 0.0);
        assert!(r.content_cells_matching < r.content_cells_total);
        let mut corrupt = task(true);
        corrupt.ideal = Drawing {
            width: 3,
            height: 2,
            cells: vec![
                vec![
                    Some(Block {
                        x: 0,
                        y: 0,
                        color: "red".into(),
                        symbol: "a,b".into(),
                    }),
                    None,
                    Some(Block::new(2, 0, "red", "*")),
                ],
                vec![None, Some(Block::new(1, 1, "blue", "#")), None],
            ],
        };
        let r = verify_answer(&corrupt, "red=*,.,red=*\n.,blue=#,.", "word");
        assert_eq!(r.verdict, 0.0);
        assert!(r.content_cells_matching < r.content_cells_total);
    }

    #[test]
    fn read_basics() {
        let t = task(false);
        // TASK/SEED absent or wrong: still 1.0 (Mohamed's fix).
        let exact = verify_read(&t, "SIZE 3 2\nSHAPE irregular\nEND\n");
        assert!(exact.correct);
        assert_eq!(exact.result, 1.0);
        let wrong_seed = verify_read(&t, "TASK nope\nSEED 999\nSIZE 3 2\nSHAPE irregular\nEND");
        assert!(wrong_seed.correct);
        let bad = verify_read(&t, "SIZE 3 2\nSHAPE line\nEND");
        assert!(!bad.correct);
        assert_eq!(bad.result, 0.0);
        assert_eq!(bad.issues.len(), 1);
        assert_eq!(normalise_text("  a   b \n\n c "), "a b\nc");
        assert!(validate_task_complete(&t).is_ok());
        // Audit 2026-12-20: empty reference / empty answer
        // never reads as correct (empty == empty false pass).
        let mut no_desc = task(false);
        no_desc.description = "TASK t1\nSEED 7\n".into();
        for answer in ["", "  \n", "TASK x\nSEED 1\n"] {
            let r = verify_read(&no_desc, answer);
            assert!(!r.correct && r.result == 0.0, "{answer:?}");
            assert!(!r.issues.is_empty());
        }
        let empty_answer = verify_read(&t, "");
        assert!(!empty_answer.correct && empty_answer.result == 0.0);
    }

    #[test]
    fn degenerate_task_never_scores_a_pass() {
        // Audit 2026-12-20: zero rules (vacuous satisfaction)
        // and empty ideal both minted verdict/result 1.0.
        let mut no_rules = task(false);
        no_rules.rules = Vec::new();
        for drawing in [no_rules.ideal.clone(), Drawing::empty(3, 2)] {
            let r = verify_drawing(&no_rules, &drawing);
            assert_eq!(r.verdict, 0.0);
            assert_eq!(r.result, 0.0);
            assert!(!r.form_issues.is_empty());
            assert_eq!(r.form_issue_count, r.form_issues.len());
        }
        let mut empty_ideal = task(true);
        empty_ideal.ideal = Drawing::empty(3, 2);
        let r = verify_drawing(&empty_ideal, &Drawing::empty(3, 2));
        assert_eq!(r.verdict, 0.0);
        assert_eq!(r.result, 0.0);
        let r = verify_answer(&no_rules, "red=*,.,red=*\n.,blue=#,.", "word");
        assert_eq!(r.verdict, 0.0);
        assert_eq!(r.result, 0.0);
    }

    fn nested_fnv(s: &str) -> (usize, u64) {
        let mut h: u64 = 14695981039346656037;
        for b in s.bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(1099511628211);
        }
        (s.len(), h)
    }

    fn nested_bare(s: &str) -> usize {
        s.matches("NaN").count() + s.matches("inf").count()
    }

    #[test]
    fn nested_json_nan_write_and_read_corrupt_floats() {
        for v in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 1e308, -1e308] {
            let mut w = WriteResult {
                result: 0.5,
                all_satisfied: false,
                test_a: Some(100.0),
                test_b: None,
                rule_results: Vec::new(),
                form_issues: vec!["gap".to_string()],
                n_filled: 3,
                reference_size: 4,
                verdict: 0.0,
                rules_satisfied: 1,
                rules_total: 2,
                contentful_rules_satisfied: 1,
                cells_matching: 5,
                cells_total: 6,
                content_score: 0.75,
                content_cells_matching: 3,
                content_cells_total: 4,
                form_score: 0.25,
                form_issue_count: 1,
            };
            w.result = v;
            w.verdict = v;
            w.test_a = Some(v);
            w.test_b = Some(v);
            w.content_score = v;
            w.form_score = v;
            let json = w.to_json();
            eprintln!(
                "write v={v} bare={} nulls={}",
                nested_bare(&json),
                json.matches("null").count()
            );
            assert_eq!(nested_bare(&json), 0, "{json}");
            if v.is_finite() {
                assert_eq!(json.matches("null").count(), 0, "{json}");
            } else {
                // result, verdict, test_a, test_b, content, form,
                // derived form_error_rate, closeness_key[0].
                assert_eq!(json.matches("null").count(), 8, "{json}");
            }
            let r = ReadResult {
                result: v,
                correct: false,
                issues: Vec::new(),
                reference_length: 10,
                model_length: 12,
                economy: v,
                canonical_length: 10,
            };
            let json = r.to_json();
            eprintln!(
                "read v={v} bare={} nulls={}",
                nested_bare(&json),
                json.matches("null").count()
            );
            assert_eq!(nested_bare(&json), 0, "{json}");
            assert_eq!(
                json.matches("null").count(),
                if v.is_finite() { 0 } else { 2 },
                "{json}"
            );
        }
    }

    #[test]
    fn nested_json_valid_fingerprint() {
        let w = WriteResult {
            result: 0.5,
            all_satisfied: false,
            test_a: Some(100.0),
            test_b: None,
            rule_results: Vec::new(),
            form_issues: vec!["gap".to_string()],
            n_filled: 3,
            reference_size: 4,
            verdict: 0.0,
            rules_satisfied: 1,
            rules_total: 2,
            contentful_rules_satisfied: 1,
            cells_matching: 5,
            cells_total: 6,
            content_score: 0.75,
            content_cells_matching: 3,
            content_cells_total: 4,
            form_score: 0.25,
            form_issue_count: 1,
        };
        let r = ReadResult {
            result: 1.0,
            correct: true,
            issues: Vec::new(),
            reference_length: 10,
            model_length: 12,
            economy: 0.8333333333333334,
            canonical_length: 10,
        };
        let joined = format!("{}\n{}", w.to_json(), r.to_json());
        assert_eq!(
            nested_fnv(&joined),
            (686, 0xf1aef7c79eb4ceda),
            "actual fingerprint for {joined}"
        );
    }
}
