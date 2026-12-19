//! Prompt AST correspondence: does the text a model sees state
//! exactly the task the engine scores?
//!
//! [`parse_prompt`] is an independent inverse of
//! `textgen::prompt`: it parses the natural-language WRITE prompt
//! back into a [`PromptAst`] (grid, shape, alphabets, rules,
//! uniqueness claim). Correspondence for a task is then three
//! exact checks: `parse(prompt(task)) == ast_from_task(task)`,
//! `render_ast(parse(prompt(task))) == prompt(task)`, and no
//! TASK/SEED leakage. A mutation attack ([`mutate_prompt_attack`])
//! fuzzes prompt text and requires the parser to never silently
//! accept a non-canonical text: anything it parses must render
//! back byte-for-byte.
//!
//! Known semantic gaps between prompt wording and checker
//! semantics are labelled, not hidden ([`SemanticGap`]): e.g. the
//! percentage sentence omits the comparison op (generated tasks
//! always use `==`, imported rules may not), percentage means
//! half-up required count rather than a literal percent, tiling
//! leaves empty cells unconstrained, and radius-2 adjacency is
//! horizontal-only. ("Any symbol may be used" used to be a gap:
//! uniqueness was proven over the finite palette while the
//! scorer accepted any symbol. Generation now proves
//! uniqueness over the expanded domain -- palette + mentioned
//! symbols + one fresh representative -- so the claim's domain
//! matches the prompt's; see
//! `engine_uniqueness::uniqueness::enforce_uniqueness_expanded`.)
//! A gap does not by itself
//! invalidate a task, but any claim that the prompt *fully*
//! specifies the scored semantics must reckon with it.

use crate::textgen::prompt;
use engine_core::program::{Rule, Task, SHAPE_KINDS};
use engine_uniqueness::independent::AttackRng;

/// The prompt as structured data: everything the WRITE prompt
/// states, nothing it does not.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PromptAst {
    /// Grid width.
    pub width: usize,
    /// Grid height.
    pub height: usize,
    /// Shape kind tag (`rectangle_solid`, ...).
    pub shape_kind: String,
    /// `"constrained"` or `"unconstrained"`.
    pub symbol_mode: String,
    /// Stated symbols; `None` when the prompt says any symbol.
    pub allowed_symbols: Option<Vec<String>>,
    /// Stated colours.
    pub allowed_colors: Vec<String>,
    /// Rules as stated, in prompt order. A percentage rule's op
    /// is not stated in the prompt; it is recorded as `==` (the
    /// only op generation emits) and flagged as a gap when the
    /// task's rule differs.
    pub rules: Vec<Rule>,
    /// Whether the prompt claims exactly one satisfying drawing.
    pub unique_claim: bool,
}

/// AST of a task, for comparison with the parsed prompt. In
/// unconstrained mode the prompt states no symbol list, so the
/// AST records `None` even though the task carries a palette
/// (the generation alphabet; the scored domain is every
/// symbol, and uniqueness is proven over the expanded domain).
pub fn ast_from_task(task: &Task) -> PromptAst {
    PromptAst {
        width: task.width,
        height: task.height,
        shape_kind: task.shape_kind.clone(),
        symbol_mode: task.symbol_mode.clone(),
        allowed_symbols: if task.symbol_mode == "constrained" {
            Some(task.allowed_symbols.clone())
        } else {
            None
        },
        allowed_colors: task.allowed_colors.clone(),
        rules: task.rules.clone(),
        unique_claim: task.unique,
    }
}

/// A place where prompt wording and scored semantics can diverge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SemanticGap {
    /// Percentage sentence does not state the comparison op.
    PercentageOpOmitted,
    /// Percentage is a half-up required count, not a literal
    /// percent of filled cells (50% of 3 requires 2).
    PercentageHalfUpRounding,
    /// Radius-2 adjacency is horizontal-only in the checker;
    /// the prompt does not say so.
    AdjacencyRadius2HorizontalOnly,
    /// Tiling constrains filled-vs-filled shifted pairs only;
    /// empty cells are unconstrained, unlike a literal repeat.
    TilingEmptyUnconstrained,
    /// Construction requires pyramid cells filled and constrains
    /// nothing else (other cells, colours, symbols free).
    ConstructionFilledOnly,
    /// The shape sentence is not a scored rule; uniqueness is
    /// over the rules alone.
    ShapeSentenceNotARule,
    /// Historical (fixed 2026-12-18): "any symbol may be used"
    /// vs uniqueness proven over the task's finite symbol
    /// palette. Generation now proves uniqueness over the
    /// expanded domain, so [`semantic_gaps`] no longer reports
    /// this for engine-generated tasks; the variant is kept so
    /// the label stays stable for old reports.
    UnconstrainedSymbolDomain,
    /// Historical (fixed 2026-12-18): the uniqueness claim was
    /// over a finite palette while the prompt allowed any
    /// symbol. The claim's domain now matches the prompt's in
    /// both modes (stated alphabets when constrained, every
    /// symbol when unconstrained), so [`semantic_gaps`] no
    /// longer reports this; kept for label stability.
    UniqueClaimFiniteDomain,
}

impl SemanticGap {
    /// Stable label.
    pub fn label(self) -> &'static str {
        match self {
            SemanticGap::PercentageOpOmitted => "percentage-op-omitted",
            SemanticGap::PercentageHalfUpRounding => "percentage-half-up-rounding",
            SemanticGap::AdjacencyRadius2HorizontalOnly => "adjacency-radius2-horizontal-only",
            SemanticGap::TilingEmptyUnconstrained => "tiling-empty-unconstrained",
            SemanticGap::ConstructionFilledOnly => "construction-filled-only",
            SemanticGap::ShapeSentenceNotARule => "shape-sentence-not-a-rule",
            SemanticGap::UnconstrainedSymbolDomain => "unconstrained-symbol-domain",
            SemanticGap::UniqueClaimFiniteDomain => "unique-claim-finite-domain",
        }
    }
}

/// Gaps present in a task's prompt, in a stable order.
pub fn semantic_gaps(task: &Task) -> Vec<SemanticGap> {
    // No unconstrained/finite-domain gap: in constrained mode
    // the prompt states the alphabets the claim is over; in
    // unconstrained mode generation proves uniqueness over the
    // expanded domain (every writable symbol), matching "any
    // symbol may be used" and the scorer.
    let mut gaps = vec![SemanticGap::ShapeSentenceNotARule];
    for rule in &task.rules {
        let gap = match rule.kind.as_str() {
            "percentage" => {
                if rule.get("op") != "==" {
                    Some(SemanticGap::PercentageOpOmitted)
                } else {
                    Some(SemanticGap::PercentageHalfUpRounding)
                }
            }
            "mixed" => Some(SemanticGap::PercentageHalfUpRounding),
            "adjacency_ban" | "adjacency_require" if rule.get("radius") == "2" => {
                Some(SemanticGap::AdjacencyRadius2HorizontalOnly)
            }
            "tiling" => Some(SemanticGap::TilingEmptyUnconstrained),
            "construction" => Some(SemanticGap::ConstructionFilledOnly),
            _ => None,
        };
        if let Some(gap) = gap {
            if !gaps.contains(&gap) {
                gaps.push(gap);
            }
        }
        // Both percentage gaps can apply at once.
        if rule.kind == "percentage"
            && rule.get("op") != "=="
            && !gaps.contains(&SemanticGap::PercentageHalfUpRounding)
        {
            gaps.push(SemanticGap::PercentageHalfUpRounding);
        }
    }
    gaps
}

// ---------------------------------------------------------------------------
// Independent rendering (second template implementation)
// ---------------------------------------------------------------------------

fn rule_sentence(rule: &Rule) -> String {
    match rule.kind.as_str() {
        "count" => {
            let head = match rule.get("op") {
                "==" => "Exactly",
                ">=" => "At least",
                _ => "At most",
            };
            format!(
                "{head} {} blocks hold {} {}",
                rule.get("n"),
                rule.get("target"),
                rule.get("value")
            )
        }
        "percentage" => format!(
            "{} percent of all filled blocks hold {} {}",
            rule.get("p"),
            rule.get("target"),
            rule.get("value")
        ),
        "mixed" => format!(
            "Exactly {} blocks hold {} {}, and {} percent of the \
             remaining blocks hold {} {}",
            rule.get("n1"),
            rule.get("target"),
            rule.get("value1"),
            rule.get("p2"),
            rule.get("target"),
            rule.get("value2")
        ),
        "equal_division" => format!(
            "The filled blocks are divided equally among {} {}, {} each",
            rule.get("target"),
            rule.get("values"),
            rule.get("each")
        ),
        "adjacency_ban" | "adjacency_require" => format!(
            "A block of {} {} next to a block of {} within {} \
             block(s) to the {}",
            rule.get("first"),
            if rule.kind == "adjacency_ban" {
                "must not be"
            } else {
                "must be"
            },
            rule.get("second"),
            rule.get("radius"),
            rule.get("direction")
        ),
        "position" => format!(
            "The block at x={}, y={} must be {} {}",
            rule.get("x"),
            rule.get("y"),
            rule.get("color"),
            rule.get("symbol")
        ),
        "symmetry" => format!("The drawing is symmetric on the {} axis", rule.get("axis")),
        "tiling" => format!(
            "The pattern repeats every {} block(s) in x and every \
             {} block(s) in y",
            rule.get("period_x"),
            rule.get("period_y")
        ),
        "exclusion" => format!(
            "The rectangle from x={}, y={} to x={}, y={} is empty",
            rule.get("x0"),
            rule.get("y0"),
            rule.get("x1"),
            rule.get("y1")
        ),
        "construction" => format!(
            "Build a {} with apex at x={}, y={} and {} rows",
            rule.get("shape"),
            rule.get("apex_x"),
            rule.get("apex_y"),
            rule.get("rows")
        ),
        other => panic!("unknown rule kind {other:?}"),
    }
}

/// Render an AST back to prompt text with an independent
/// template. For a generated task this must equal
/// `textgen::prompt(task)` byte-for-byte.
pub fn render_ast(ast: &PromptAst) -> String {
    let mut sentences = vec![
        format!(
            "Draw on a {} by {} grid of blocks, x from 0 to {} left \
             to right, y from 0 to {} top to bottom.",
            ast.width,
            ast.height,
            ast.width - 1,
            ast.height - 1
        ),
        format!("The shape is a {}.", ast.shape_kind.replace('_', " ")),
    ];
    match &ast.allowed_symbols {
        Some(symbols) => sentences.push(format!(
            "Use only these symbols: {}. Use only these colours: {}.",
            symbols.join(", "),
            ast.allowed_colors.join(", ")
        )),
        None => sentences.push(format!(
            "Any symbol may be used. Use only these colours: {}.",
            ast.allowed_colors.join(", ")
        )),
    }
    let rules: Vec<String> = ast.rules.iter().map(|r| rule_sentence(r) + ".").collect();
    sentences.push(format!("General rules: {}", rules.join(" ")));
    if ast.unique_claim {
        sentences.push("There is exactly one drawing that satisfies all the rules.".to_string());
    }
    sentences.join(" ")
}

// ---------------------------------------------------------------------------
// Parsing (inverse of the prompt template, strict)
// ---------------------------------------------------------------------------

fn take_until<'a>(text: &'a str, delimiter: &str) -> Result<(&'a str, &'a str), String> {
    match text.find(delimiter) {
        Some(idx) => Ok((&text[..idx], &text[idx + delimiter.len()..])),
        None => Err(format!("prompt is missing {delimiter:?}")),
    }
}

fn parse_usize(text: &str, what: &str) -> Result<usize, String> {
    // Canonical spelling only: a leading zero ("02") parses to the
    // same AST but renders differently -- a silent acceptance the
    // mutation attack found.
    if text.len() > 1 && text.starts_with('0') {
        return Err(format!("prompt {what} is not canonical: {text:?}"));
    }
    text.parse::<usize>()
        .map_err(|_| format!("prompt {what} is not a number: {text:?}"))
}

fn parse_rule_sentence(sentence: &str) -> Result<Rule, String> {
    let words: Vec<&str> = sentence.split(' ').collect();
    let bad = || format!("unparseable rule sentence: {sentence:?}");
    // Checked construction: mutated text must yield Err, never panic.
    let rule = |kind: &str, pairs: &[(&str, &str)]| -> Result<Rule, String> {
        let params = engine_core::program::try_rule_params(kind, pairs)?;
        Rule::try_new(kind, params)
    };
    // count: Exactly|At least|At most N blocks hold TARGET VALUE
    if words.len() == 6 && words[0] == "Exactly" && words[2] == "blocks" && words[3] == "hold" {
        return rule(
            "count",
            &[
                ("target", words[4]),
                ("value", words[5]),
                ("n", words[1]),
                ("op", "=="),
            ],
        );
    }
    if words.len() == 7
        && words[0] == "At"
        && (words[1] == "least" || words[1] == "most")
        && words[3] == "blocks"
        && words[4] == "hold"
    {
        return rule(
            "count",
            &[
                ("target", words[5]),
                ("value", words[6]),
                ("n", words[2]),
                ("op", if words[1] == "least" { ">=" } else { "<=" }),
            ],
        );
    }
    // percentage: P percent of all filled blocks hold TARGET VALUE
    if words.len() == 9
        && words[1] == "percent"
        && words[2..7] == ["of", "all", "filled", "blocks", "hold"]
    {
        return rule(
            "percentage",
            &[
                ("target", words[7]),
                ("value", words[8]),
                ("p", words[0]),
                ("op", "=="),
            ],
        );
    }
    // mixed: Exactly N1 blocks hold TARGET V1, and P2 percent of
    // the remaining blocks hold TARGET V2
    if words.len() == 16
        && words[0] == "Exactly"
        && words[2] == "blocks"
        && words[3] == "hold"
        && words[6] == "and"
        && words[8] == "percent"
        && words[9..14] == ["of", "the", "remaining", "blocks", "hold"]
        && words[14] == words[4]
    {
        let v1 = words[5].strip_suffix(',').ok_or_else(bad)?;
        return rule(
            "mixed",
            &[
                ("target", words[4]),
                ("value1", v1),
                ("n1", words[1]),
                ("value2", words[15]),
                ("p2", words[7]),
            ],
        );
    }
    // equal_division: The filled blocks are divided equally among
    // TARGET VALUES, EACH each
    if words.len() == 11
        && words[..7]
            == [
                "The", "filled", "blocks", "are", "divided", "equally", "among",
            ]
        && words[10] == "each"
    {
        let values = words[8].strip_suffix(',').ok_or_else(bad)?;
        return rule(
            "equal_division",
            &[("target", words[7]), ("values", values), ("each", words[9])],
        );
    }
    // adjacency: A block of FIRST must [not] be next to a block
    // of SECOND within R block(s) to the DIRECTION
    if words.len() >= 13 && words[0] == "A" && words[1] == "block" && words[2] == "of" {
        let (kind, rest) = if words[4..7] == ["must", "not", "be"] {
            ("adjacency_ban", &words[7..])
        } else if words[4..6] == ["must", "be"] {
            ("adjacency_require", &words[6..])
        } else {
            return Err(bad());
        };
        // rest: next to a block of SECOND within R block(s) to the DIR
        if rest.len() == 12
            && rest[..5] == ["next", "to", "a", "block", "of"]
            && rest[6] == "within"
            && rest[8] == "block(s)"
            && rest[9..11] == ["to", "the"]
        {
            return rule(
                kind,
                &[
                    ("first", words[3]),
                    ("second", rest[5]),
                    ("direction", rest[11]),
                    ("radius", rest[7]),
                ],
            );
        }
        return Err(bad());
    }
    // position: The block at x=X, y=Y must be COLOR SYMBOL
    if words.len() == 9
        && words[..4] == ["The", "block", "at", words[3]]
        && words[5..7] == ["must", "be"]
    {
        let x = words[3]
            .strip_prefix("x=")
            .and_then(|s| s.strip_suffix(','))
            .ok_or_else(bad)?;
        let y = words[4].strip_prefix("y=").ok_or_else(bad)?;
        return rule(
            "position",
            &[
                ("x", x),
                ("y", y),
                ("color", words[7]),
                ("symbol", words[8]),
            ],
        );
    }
    // symmetry: The drawing is symmetric on the AXIS axis
    if words.len() == 8
        && words[..6] == ["The", "drawing", "is", "symmetric", "on", "the"]
        && words[7] == "axis"
    {
        return rule("symmetry", &[("axis", words[6])]);
    }
    // tiling: The pattern repeats every PX block(s) in x and
    // every PY block(s) in y
    if words.len() == 16
        && words[0] == "Exactly"
        && words[2] == "blocks"
        && words[3] == "hold"
        && words[6] == "and"
        && words[8] == "percent"
        && words[9..14] == ["of", "the", "remaining", "blocks", "hold"]
        && words[14] == words[4]
    {
        let v1 = words[5].strip_suffix(',').ok_or_else(bad)?;
        return rule(
            "mixed",
            &[
                ("target", words[4]),
                ("value1", v1),
                ("n1", words[1]),
                ("value2", words[15]),
                ("p2", words[7]),
            ],
        );
    }
    // equal_division: The filled blocks are divided equally among
    // TARGET VALUES, EACH each
    if words.len() == 11
        && words[..7]
            == [
                "The", "filled", "blocks", "are", "divided", "equally", "among",
            ]
        && words[10] == "each"
    {
        let values = words[8].strip_suffix(',').ok_or_else(bad)?;
        return rule(
            "equal_division",
            &[("target", words[7]), ("values", values), ("each", words[9])],
        );
    }
    // adjacency: A block of FIRST must [not] be next to a block
    // of SECOND within R block(s) to the DIRECTION
    if words.len() >= 13 && words[0] == "A" && words[1] == "block" && words[2] == "of" {
        let (kind, rest) = if words[4..7] == ["must", "not", "be"] {
            ("adjacency_ban", &words[7..])
        } else if words[4..6] == ["must", "be"] {
            ("adjacency_require", &words[6..])
        } else {
            return Err(bad());
        };
        // rest: next to a block of SECOND within R block(s) to the DIR
        if rest.len() == 12
            && rest[..5] == ["next", "to", "a", "block", "of"]
            && rest[6] == "within"
            && rest[8] == "block(s)"
            && rest[9..11] == ["to", "the"]
        {
            return rule(
                kind,
                &[
                    ("first", words[3]),
                    ("second", rest[5]),
                    ("direction", rest[11]),
                    ("radius", rest[7]),
                ],
            );
        }
        return Err(bad());
    }
    // position: The block at x=X, y=Y must be COLOR SYMBOL
    if words.len() == 9
        && words[..4] == ["The", "block", "at", words[3]]
        && words[5..7] == ["must", "be"]
    {
        let x = words[3]
            .strip_prefix("x=")
            .and_then(|s| s.strip_suffix(','))
            .ok_or_else(bad)?;
        let y = words[4].strip_prefix("y=").ok_or_else(bad)?;
        return rule(
            "position",
            &[
                ("x", x),
                ("y", y),
                ("color", words[7]),
                ("symbol", words[8]),
            ],
        );
    }
    // symmetry: The drawing is symmetric on the AXIS axis
    if words.len() == 8
        && words[..6] == ["The", "drawing", "is", "symmetric", "on", "the"]
        && words[7] == "axis"
    {
        return rule("symmetry", &[("axis", words[6])]);
    }
    // tiling: The pattern repeats every PX block(s) in x and
    // every PY block(s) in y
    if words.len() == 13
        && words[..4] == ["The", "pattern", "repeats", "every"]
        && words[5] == "block(s)"
        && words[6..9] == ["in", "x", "and"]
        && words[9] == "every"
        && words[11] == "block(s)"
        && words[12] == "in"
    {
        // words[12] is "in", y is missing -- handled below.
        return Err(bad());
    }
    if words.len() == 14
        && words[..4] == ["The", "pattern", "repeats", "every"]
        && words[5] == "block(s)"
        && words[6..9] == ["in", "x", "and"]
        && words[9] == "every"
        && words[11] == "block(s)"
        && words[12..] == ["in", "y"]
    {
        return rule("tiling", &[("period_x", words[4]), ("period_y", words[10])]);
    }
    // exclusion: The rectangle from x=X0, y=Y0 to x=X1, y=Y1 is empty
    if words.len() == 10
        && words[..3] == ["The", "rectangle", "from"]
        && words[8..] == ["is", "empty"]
    {
        let x0 = words[3]
            .strip_prefix("x=")
            .and_then(|s| s.strip_suffix(','))
            .ok_or_else(bad)?;
        let y0 = words[4].strip_prefix("y=").ok_or_else(bad)?;
        let x1 = words[6]
            .strip_prefix("x=")
            .and_then(|s| s.strip_suffix(','))
            .ok_or_else(bad)?;
        let y1 = words[7].strip_prefix("y=").ok_or_else(bad)?;
        if words[5] != "to" {
            return Err(bad());
        }
        return rule(
            "exclusion",
            &[("x0", x0), ("y0", y0), ("x1", x1), ("y1", y1)],
        );
    }
    // construction: Build a SHAPE with apex at x=X, y=Y and R rows
    if words.len() == 11
        && words[..2] == ["Build", "a"]
        && words[3..6] == ["with", "apex", "at"]
        && words[10] == "rows"
    {
        let x = words[6]
            .strip_prefix("x=")
            .and_then(|s| s.strip_suffix(','))
            .ok_or_else(bad)?;
        let y = words[7].strip_prefix("y=").ok_or_else(bad)?;
        if words[8] != "and" {
            return Err(bad());
        }
        return rule(
            "construction",
            &[
                ("shape", words[2]),
                ("apex_x", x),
                ("apex_y", y),
                ("rows", words[9]),
            ],
        );
    }
    Err(bad())
}

/// Parse a WRITE prompt back into its AST. Strict: any deviation
/// from the template is `Err`, never a guessed AST.
pub fn parse_prompt(text: &str) -> Result<PromptAst, String> {
    let (head, rest) = take_until(text, " grid of blocks, x from 0 to ")?;
    let dims: Vec<&str> = head
        .strip_prefix("Draw on a ")
        .ok_or("prompt must start with 'Draw on a '")?
        .split(" by ")
        .collect();
    if dims.len() != 2 {
        return Err(format!("bad prompt grid head: {head:?}"));
    }
    let width = parse_usize(dims[0], "width")?;
    let height = parse_usize(dims[1], "height")?;
    if width == 0 || height == 0 {
        return Err("prompt grid must be positive".to_string());
    }
    let expected_bounds = format!(
        "{} left to right, y from 0 to {} top to bottom. The shape is a ",
        width - 1,
        height - 1
    );
    let rest = rest
        .strip_prefix(&expected_bounds)
        .ok_or("prompt grid bounds do not match its size")?;
    let (shape_text, rest) = take_until(rest, ". ")?;
    let shape_kind = SHAPE_KINDS
        .iter()
        .find(|k| k.replace('_', " ") == shape_text)
        .ok_or_else(|| format!("unknown prompt shape {shape_text:?}"))?
        .to_string();

    let (symbol_mode, allowed_symbols, rest) =
        if let Some(after) = rest.strip_prefix("Use only these symbols: ") {
            let (symbols, after) = take_until(after, ". Use only these colours: ")?;
            (
                "constrained".to_string(),
                Some(symbols.split(", ").map(|s| s.to_string()).collect()),
                after,
            )
        } else if let Some(after) =
            rest.strip_prefix("Any symbol may be used. Use only these colours: ")
        {
            ("unconstrained".to_string(), None, after)
        } else {
            return Err("prompt alphabet sentence not recognised".to_string());
        };
    let (colors, rest) = take_until(rest, ". General rules: ")?;
    let allowed_colors: Vec<String> = colors.split(", ").map(|s| s.to_string()).collect();
    if allowed_colors.iter().any(|c| c.is_empty()) {
        return Err("prompt colour list is empty".to_string());
    }

    let unique_suffix = " There is exactly one drawing that satisfies all the rules.";
    let (rules_text, unique_claim) = match rest.strip_suffix(unique_suffix) {
        Some(stripped) => (stripped, true),
        None => (rest, false),
    };
    let rules_text = rules_text
        .strip_suffix('.')
        .ok_or("prompt rules must end with a period")?;
    if rules_text.is_empty() {
        return Err("prompt states no rules".to_string());
    }
    let mut rules = Vec::new();
    for sentence in rules_text.split(". ") {
        rules.push(parse_rule_sentence(sentence)?);
    }
    Ok(PromptAst {
        width,
        height,
        shape_kind,
        symbol_mode,
        allowed_symbols,
        allowed_colors,
        rules,
        unique_claim,
    })
}

// ---------------------------------------------------------------------------
// Correspondence check + mutation attack
// ---------------------------------------------------------------------------

/// Correspondence report for one task.
#[derive(Clone, Debug)]
pub struct CorrespondenceReport {
    /// `parse(prompt(task)) == ast_from_task(task)`.
    pub ast_equal: bool,
    /// `render_ast(parse(prompt(task))) == prompt(task)`.
    pub render_equal: bool,
    /// Stored `task.prompt` equals a fresh `prompt(task)`
    /// (vacuously true when the stored prompt is empty).
    pub stored_prompt_equal: bool,
    /// Prompt contains a TASK/SEED bookkeeping leak.
    pub leaks_task_seed: bool,
    /// Labelled semantic gaps in this prompt.
    pub gaps: Vec<SemanticGap>,
    /// Hard mismatches (empty = exact correspondence).
    pub mismatches: Vec<String>,
}

impl CorrespondenceReport {
    /// Exact correspondence on every hard check. Gaps are
    /// labelled separately and do not flip this verdict.
    pub fn passed(&self) -> bool {
        self.mismatches.is_empty()
    }
}

/// Check prompt<->task correspondence exactly.
pub fn check_correspondence(task: &Task) -> CorrespondenceReport {
    let text = prompt(task);
    let mut mismatches = Vec::new();
    let leaks = text.contains("TASK ") || text.contains("SEED ");
    if leaks {
        mismatches.push("prompt leaks TASK/SEED bookkeeping".to_string());
    }
    let stored_prompt_equal = task.prompt.is_empty() || task.prompt == text;
    if !stored_prompt_equal {
        mismatches.push("stored task.prompt differs from prompt(task)".to_string());
    }
    let (ast_equal, render_equal) = match parse_prompt(&text) {
        Ok(ast) => {
            let ast_equal = ast == ast_from_task(task);
            if !ast_equal {
                mismatches.push(format!(
                    "parsed prompt AST differs from task AST: parsed={ast:?} task={:?}",
                    ast_from_task(task)
                ));
            }
            let render_equal = render_ast(&ast) == text;
            if !render_equal {
                mismatches.push("render(parse(prompt)) != prompt".to_string());
            }
            (ast_equal, render_equal)
        }
        Err(e) => {
            mismatches.push(format!("prompt does not parse: {e}"));
            (false, false)
        }
    };
    CorrespondenceReport {
        ast_equal,
        render_equal,
        stored_prompt_equal,
        leaks_task_seed: leaks,
        gaps: semantic_gaps(task),
        mismatches,
    }
}

/// Mutation attack report.
#[derive(Clone, Debug)]
pub struct MutationReport {
    /// Seed used.
    pub seed: u64,
    /// Mutations tried.
    pub cases: usize,
    /// Mutations the parser rejected (good).
    pub rejected: usize,
    /// Mutations parsed and rendered back byte-for-byte
    /// (a different canonical prompt; good).
    pub canonical_other: usize,
    /// Silent acceptances: parsed but not canonical (bad).
    pub silent_acceptances: Vec<String>,
}

impl MutationReport {
    /// True iff no silent acceptance occurred. Empirical,
    /// bounded by seed/cases -- not a proof about all strings.
    pub fn passed(&self) -> bool {
        self.silent_acceptances.is_empty()
    }
}

/// Fuzz prompt text with seeded mutations (replace/delete/insert/
/// digit-flip). Criterion: the parser must never silently accept
/// a non-canonical prompt -- anything it parses must render back
/// byte-for-byte.
pub fn mutate_prompt_attack(task: &Task, seed: u64, cases: usize) -> MutationReport {
    let original = prompt(task);
    let mut rng = AttackRng::new(seed);
    let mut report = MutationReport {
        seed,
        cases,
        rejected: 0,
        canonical_other: 0,
        silent_acceptances: Vec::new(),
    };
    let alphabet: Vec<char> = "abz019 .,=xX*#:".chars().collect();
    for case in 0..cases {
        let mut chars: Vec<char> = original.chars().collect();
        if chars.is_empty() {
            break;
        }
        let pos = rng.below(chars.len());
        match rng.below(4) {
            0 => chars[pos] = *rng.pick(&alphabet),
            1 => {
                chars.remove(pos);
            }
            2 => chars.insert(pos, *rng.pick(&alphabet)),
            _ => {
                // Flip a digit somewhere (or fall back to replace).
                let digits: Vec<usize> = chars
                    .iter()
                    .enumerate()
                    .filter(|(_, c)| c.is_ascii_digit())
                    .map(|(i, _)| i)
                    .collect();
                if digits.is_empty() {
                    chars[pos] = *rng.pick(&alphabet);
                } else {
                    let at = *rng.pick(&digits);
                    let d = chars[at].to_digit(10).unwrap();
                    chars[at] = char::from_digit((d + 1 + rng.below(9) as u32) % 10, 10).unwrap();
                }
            }
        }
        let mutated: String = chars.into_iter().collect();
        match parse_prompt(&mutated) {
            Err(_) => report.rejected += 1,
            Ok(ast) => {
                if render_ast(&ast) == mutated {
                    report.canonical_other += 1;
                } else if report.silent_acceptances.len() < 20 {
                    report.silent_acceptances.push(format!(
                        "seed={seed} case={case}: parsed but renders differently: {mutated:?}"
                    ));
                }
            }
        }
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_core::blocks::{Block, Drawing};

    fn task_with(rules: Vec<Rule>, mode: &str, unique: bool) -> Task {
        let ideal = Drawing::from_cells(
            3,
            2,
            [Block::new(0, 0, "red", "*"), Block::new(1, 0, "red", "*")],
        );
        let mut task = Task::new(
            "T",
            1,
            3,
            2,
            "rectangle_solid",
            mode,
            vec!["*".into(), "#".into()],
            vec!["red".into(), "blue".into()],
            rules,
            ideal,
        );
        task.unique = unique;
        task.prompt = prompt(&task);
        task
    }

    fn all_kind_rules() -> Vec<Rule> {
        vec![
            Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("n", "2"),
                    ("op", ">="),
                ],
            ),
            Rule::from_pairs(
                "percentage",
                &[
                    ("target", "color"),
                    ("value", "red"),
                    ("p", "50"),
                    ("op", "=="),
                ],
            ),
            Rule::from_pairs(
                "mixed",
                &[
                    ("target", "symbol"),
                    ("value1", "*"),
                    ("n1", "1"),
                    ("value2", "#"),
                    ("p2", "50"),
                ],
            ),
            Rule::from_pairs(
                "equal_division",
                &[("target", "color"), ("values", "red,blue"), ("each", "1")],
            ),
            Rule::from_pairs(
                "adjacency_ban",
                &[
                    ("first", "color:red"),
                    ("second", "symbol:#"),
                    ("direction", "any"),
                    ("radius", "2"),
                ],
            ),
            Rule::from_pairs(
                "adjacency_require",
                &[
                    ("first", "color:red"),
                    ("second", "color:blue"),
                    ("direction", "right"),
                    ("radius", "1"),
                ],
            ),
            Rule::from_pairs(
                "position",
                &[("x", "0"), ("y", "0"), ("color", "red"), ("symbol", "*")],
            ),
            Rule::from_pairs("symmetry", &[("axis", "both")]),
            Rule::from_pairs("tiling", &[("period_x", "2"), ("period_y", "1")]),
            Rule::from_pairs(
                "exclusion",
                &[("x0", "0"), ("y0", "1"), ("x1", "2"), ("y1", "1")],
            ),
            Rule::from_pairs(
                "construction",
                &[
                    ("shape", "pyramid"),
                    ("apex_x", "1"),
                    ("apex_y", "0"),
                    ("rows", "2"),
                ],
            ),
        ]
    }

    #[test]
    fn prompt_round_trips_all_rule_kinds() {
        for mode in ["constrained", "unconstrained"] {
            let task = task_with(all_kind_rules(), mode, true);
            let report = check_correspondence(&task);
            assert!(report.passed(), "{mode}: {:?}", report.mismatches);
            assert!(report.ast_equal && report.render_equal);
            assert!(!report.leaks_task_seed);
            // Gaps are labelled, not hidden.
            let labels: Vec<&str> = report.gaps.iter().map(|g| g.label()).collect();
            assert!(labels.contains(&"tiling-empty-unconstrained"));
            assert!(labels.contains(&"adjacency-radius2-horizontal-only"));
            assert!(labels.contains(&"percentage-half-up-rounding"));
            // The unconstrained domain gap is fixed: uniqueness
            // is proven over the expanded any-symbol domain, so
            // neither historical label is reported any more.
            assert!(!labels.contains(&"unconstrained-symbol-domain"));
            assert!(!labels.contains(&"unique-claim-finite-domain"));
        }
    }

    #[test]
    fn percentage_op_omission_is_detected_not_silent() {
        let rules = vec![Rule::from_pairs(
            "percentage",
            &[
                ("target", "color"),
                ("value", "red"),
                ("p", "50"),
                ("op", ">="),
            ],
        )];
        let task = task_with(rules, "constrained", false);
        let report = check_correspondence(&task);
        // The prompt cannot state op>=, so AST equality must fail
        // loudly and the gap must be labelled.
        assert!(!report.passed());
        assert!(report.gaps.contains(&SemanticGap::PercentageOpOmitted));
    }

    #[test]
    fn mutation_attack_never_silently_accepts() {
        let task = task_with(all_kind_rules(), "constrained", true);
        let report = mutate_prompt_attack(&task, 42, 400);
        assert!(report.passed(), "{:?}", report.silent_acceptances);
        assert_eq!(report.rejected + report.canonical_other, 400);
        assert!(report.rejected > 200, "parser too lax: {report:?}");
    }
}
