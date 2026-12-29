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
//! The wording states checker semantics literally: the shape is
//! explicitly only a base-family label and the rules are the
//! complete specification; percentage comparison and half-up
//! rounding, exact adjacency neighbourhoods, tiling's empty-cell
//! freedom, and construction's filled-only force are all stated.
//! Historical gap labels are retained for old reports, but
//! [`semantic_gaps`] returns none for current wording. ("Any symbol may be used" used to be a gap:
//! uniqueness was proven over the finite palette while the
//! scorer accepted any symbol. Generation now proves
//! uniqueness over the expanded domain -- palette + mentioned
//! symbols + one fresh representative -- so the claim's domain
//! matches the prompt's; see
//! `engine_uniqueness::uniqueness::enforce_uniqueness_expanded`.)
//! A reported gap is a hard correspondence failure: issuance
//! gates must refuse a task whose prompt does not fully specify
//! the scored semantics.

use crate::textgen::{answer_format_sentence, prompt};
use engine_core::blocks::is_valid_token;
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
    /// Rules as stated, in prompt order, including percentage
    /// comparison operators.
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
///
/// Current wording explicitly states every formerly implicit
/// semantic choice, so this is empty. The enum variants remain
/// as stable historical labels; if a future wording change
/// reintroduces an unstated choice, report it here and
/// [`CorrespondenceReport::passed`] will fail closed.
pub fn semantic_gaps(_task: &Task) -> Vec<SemanticGap> {
    Vec::new()
}

// ---------------------------------------------------------------------------
// Independent rendering (second template implementation)
// ---------------------------------------------------------------------------

fn param<'a>(rule: &'a Rule, key: &str) -> &'a str {
    // Hand-built corrupt rule: render "?" instead of panicking;
    // correspondence then fails closed on the mismatch.
    rule.get_opt(key).unwrap_or("?")
}

fn rule_sentence(rule: &Rule) -> String {
    // Mirror of textgen's guard: a corrupt rule renders visibly
    // unknown, never as a different valid specification (an
    // unknown count op previously became "At most" in both
    // templates, so the two agreed on the wrong text).
    if !crate::textgen::rule_params_valid(rule) {
        return format!("Unknown rule {:?}", rule.kind);
    }
    match rule.kind.as_str() {
        "count" => {
            let head = match param(rule, "op") {
                "==" => "Exactly",
                ">=" => "At least",
                _ => "At most",
            };
            format!(
                "{head} {} blocks hold {} {}",
                param(rule, "n"),
                param(rule, "target"),
                param(rule, "value")
            )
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
        other => format!("Unknown rule {other:?}"),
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
            ast.width.saturating_sub(1),
            ast.height.saturating_sub(1)
        ),
        format!(
            "The base shape family is {}; that label is not an extra rule, and the general rules below are the complete specification, including any empty cells or deviations they require.",
            ast.shape_kind.replace('_', " ")
        ),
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
    // The scored answer format is part of the prompt contract:
    // a prompt that states the rules but not the form the
    // scorer accepts does not fully specify the task
    // (audit 2026-12-20).
    sentences.push(answer_format_sentence(ast.width, ast.height));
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
    // mutation attack found. A leading "+" ("+2") did the same
    // and the mutation alphabet never generated one.
    if text.is_empty()
        || !text.chars().all(|c| c.is_ascii_digit())
        || (text.len() > 1 && text.starts_with('0'))
    {
        return Err(format!("prompt {what} is not canonical: {text:?}"));
    }
    text.parse::<usize>()
        .map_err(|_| format!("prompt {what} is not a number: {text:?}"))
}

fn parse_rule_sentence(sentence: &str) -> Result<Rule, String> {
    let words: Vec<&str> = sentence.split(' ').collect();
    let bad = || format!("unparseable rule sentence: {sentence:?}");
    let rule = |kind: &str, pairs: &[(&str, &str)]| -> Result<Rule, String> {
        let params = engine_core::program::try_rule_params(kind, pairs)?;
        let rule = Rule::try_new(kind, params)?;
        // Documented parameter domains: "Exactly abc blocks",
        // "symmetric across the diagonal axis" and a banana
        // target previously parsed, rendered back byte-for-byte
        // and passed correspondence, stating a rule the checker
        // cannot evaluate.
        if !crate::textgen::rule_params_valid(&rule) {
            return Err(bad());
        }
        Ok(rule)
    };
    // count
    if words.len() == 6 && words[0] == "Exactly" && words[2..4] == ["blocks", "hold"] {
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
        && words[3..5] == ["blocks", "hold"]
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
    // percentage: comparison and half-up rounding are explicit.
    // The number of blocks holding TARGET VALUE is exactly|at least|at most
    // P percent of all filled blocks, rounded half up to a whole number of blocks
    if words.len() >= 21
        && words[..5] == ["The", "number", "of", "blocks", "holding"]
        && words[7] == "is"
    {
        let (op, p_idx) = if words[8] == "exactly" {
            ("==", 9)
        } else if words[8..10] == ["at", "least"] {
            (">=", 10)
        } else if words[8..10] == ["at", "most"] {
            ("<=", 10)
        } else {
            return Err(bad());
        };
        if words.len() == p_idx + 15
            && words[p_idx + 1..]
                == [
                    "percent", "of", "all", "filled", "blocks,", "rounded", "half", "up", "to",
                    "a", "whole", "number", "of", "blocks",
                ]
        {
            return rule(
                "percentage",
                &[
                    ("target", words[5]),
                    ("value", words[6]),
                    ("p", words[p_idx]),
                    ("op", op),
                ],
            );
        }
        return Err(bad());
    }
    // mixed
    if words.len() == 33
        && words[0] == "Exactly"
        && words[2..4] == ["blocks", "hold"]
        && words[6..14]
            == [
                "and",
                "among",
                "the",
                "remaining",
                "blocks",
                "the",
                "number",
                "holding",
            ]
        && words[14] == words[4]
        && words[16..19] == ["is", "exactly", words[18]]
        && words[19..]
            == [
                "percent",
                "of",
                "the",
                "remaining",
                "blocks,",
                "rounded",
                "half",
                "up",
                "to",
                "a",
                "whole",
                "number",
                "of",
                "blocks",
            ]
    {
        let v1 = words[5].strip_suffix(',').ok_or_else(bad)?;
        return rule(
            "mixed",
            &[
                ("target", words[4]),
                ("value1", v1),
                ("n1", words[1]),
                ("value2", words[15]),
                ("p2", words[18]),
            ],
        );
    }
    // equal_division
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
    // adjacency: exact neighbourhood phrase determines radius/direction.
    if words.len() >= 9 && words[..3] == ["A", "block", "of"] {
        let (kind, rest) = if words[4..7] == ["must", "not", "have"] {
            ("adjacency_ban", &words[7..])
        } else if words[4..6] == ["must", "have"] {
            ("adjacency_require", &words[6..])
        } else {
            return Err(bad());
        };
        if rest.len() < 4 || rest[..3] != ["a", "block", "of"] {
            return Err(bad());
        }
        let location = rest[4..].join(" ");
        let (radius, direction) = match location.as_str() {
            "in one of the four side-sharing neighbouring cells" => ("1", "any"),
            "in the immediately neighbouring cell to the left" => ("1", "left"),
            "in the immediately neighbouring cell to the right" => ("1", "right"),
            "in the same row, one or two cells away on either side" => ("2", "any"),
            "in the same row, one or two cells to the left" => ("2", "left"),
            "in the same row, one or two cells to the right" => ("2", "right"),
            _ => return Err(bad()),
        };
        return rule(
            kind,
            &[
                ("first", words[3]),
                ("second", rest[3]),
                ("direction", direction),
                ("radius", radius),
            ],
        );
    }
    // position
    if words.len() == 9 && words[..3] == ["The", "block", "at"] && words[5..7] == ["must", "be"] {
        let x = words[3]
            .strip_prefix("x=")
            .and_then(|v| v.strip_suffix(','))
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
    // symmetry
    if words
        == [
            "The",
            "drawing",
            "is",
            "symmetric",
            "across",
            "both",
            "the",
            "vertical",
            "and",
            "horizontal",
            "axes",
        ]
    {
        return rule("symmetry", &[("axis", "both")]);
    }
    if words.len() == 8
        && words[..6] == ["The", "drawing", "is", "symmetric", "across", "the"]
        && words[7] == "axis"
    {
        return rule("symmetry", &[("axis", words[6])]);
    }
    // tiling: filled/filled only; empty unconstrained, explicitly.
    if words.len() == 37
        && words[..9]
            == [
                "For", "every", "filled", "cell,", "any", "filled", "cell", "shifted", "right",
            ]
        && words[9] == "by"
        && words[11..14] == ["block(s),", "shifted", "down"]
        && words[14] == "by"
        && words[16..]
            == [
                "block(s),",
                "or",
                "shifted",
                "by",
                "both",
                "amounts",
                "together",
                "holds",
                "the",
                "same",
                "colour",
                "and",
                "symbol;",
                "empty",
                "cells",
                "are",
                "not",
                "constrained",
                "by",
                "this",
                "rule",
            ]
    {
        return rule(
            "tiling",
            &[("period_x", words[10]), ("period_y", words[15])],
        );
    }
    // exclusion
    if words.len() == 10
        && words[..3] == ["The", "rectangle", "from"]
        && words[8..] == ["is", "empty"]
    {
        let x0 = words[3]
            .strip_prefix("x=")
            .and_then(|v| v.strip_suffix(','))
            .ok_or_else(bad)?;
        let y0 = words[4].strip_prefix("y=").ok_or_else(bad)?;
        let x1 = words[6]
            .strip_prefix("x=")
            .and_then(|v| v.strip_suffix(','))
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
    // construction
    if words.len() == 33
        && words[..4] == ["Every", "cell", "of", "the"]
        && words[5..8] == ["with", "apex", "at"]
        && words[12..]
            == [
                "rows",
                "(row",
                "widths",
                "1,",
                "3,",
                "5",
                "and",
                "so",
                "on",
                "downward)",
                "is",
                "filled;",
                "this",
                "rule",
                "alone",
                "does",
                "not",
                "forbid",
                "filled",
                "cells",
                "elsewhere",
            ]
    {
        let x = words[8]
            .strip_prefix("x=")
            .and_then(|v| v.strip_suffix(','))
            .ok_or_else(bad)?;
        let y = words[9].strip_prefix("y=").ok_or_else(bad)?;
        if words[10] != "and" {
            return Err(bad());
        }
        // words: Every0 cell1 of2 the3 SHAPE4 with5 apex6 at7 x8 y9 and10 ROWS11 rows12...
        return rule(
            "construction",
            &[
                ("shape", words[4]),
                ("apex_x", x),
                ("apex_y", y),
                ("rows", words[11]),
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
        "{} left to right, y from 0 to {} top to bottom. The base shape family is ",
        width - 1,
        height - 1
    );
    let rest = rest
        .strip_prefix(&expected_bounds)
        .ok_or("prompt grid bounds do not match its size")?;
    let (shape_text, rest) = take_until(
        rest,
        "; that label is not an extra rule, and the general rules below are the complete specification, including any empty cells or deviations they require. ",
    )?;
    let shape_kind = SHAPE_KINDS
        .iter()
        .find(|k| k.replace('_', " ") == shape_text)
        .ok_or_else(|| format!("unknown prompt shape {shape_text:?}"))?
        .to_string();

    let (symbol_mode, allowed_symbols, rest): (String, Option<Vec<String>>, &str) =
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
    // Alphabets must be non-empty valid tokens without
    // duplicates: an empty symbol list ("symbols: . Use...")
    // previously parsed as one empty symbol.
    let bad_alphabet = |a: &[String]| {
        a.is_empty()
            || a.iter().any(|t| !is_valid_token(t))
            || (1..a.len()).any(|i| a[..i].contains(&a[i]))
    };
    if bad_alphabet(&allowed_colors) {
        return Err("prompt colour list is empty or invalid".to_string());
    }
    if let Some(symbols) = &allowed_symbols {
        if bad_alphabet(symbols) {
            return Err("prompt symbol list is empty or invalid".to_string());
        }
    }

    // The exact scored answer format must close the prompt;
    // a prompt without it (the pre-2026-12-20 wording) or with
    // a different form stated is not canonical.
    let format_suffix = format!(" {}", answer_format_sentence(width, height));
    let rest = rest
        .strip_suffix(&format_suffix)
        .ok_or("prompt does not close with the exact scored answer-format sentence")?;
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
    /// Stored `task.prompt` equals a fresh `prompt(task)`.
    /// An empty stored prompt is NOT vacuously equal (D2,
    /// 2026-12-29): a task with no stored prompt has not stated
    /// anything to a model, so correspondence fails closed.
    pub stored_prompt_equal: bool,
    /// Prompt contains a TASK/SEED bookkeeping leak.
    pub leaks_task_seed: bool,
    /// Labelled semantic gaps in this prompt.
    pub gaps: Vec<SemanticGap>,
    /// Hard mismatches (empty = exact correspondence).
    pub mismatches: Vec<String>,
}

impl CorrespondenceReport {
    /// Exact correspondence on every hard check, with no
    /// unstated semantic gap. A gap fails closed.
    pub fn passed(&self) -> bool {
        self.mismatches.is_empty() && self.gaps.is_empty()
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
    let stored_prompt_equal = !task.prompt.is_empty() && task.prompt == text;
    if task.prompt.is_empty() {
        mismatches.push(
            "stored task.prompt is empty: no prompt was stored/issued for this task".to_string(),
        );
    } else if !stored_prompt_equal {
        mismatches.push("stored task.prompt differs from prompt(task)".to_string());
    }
    // The prompt states the task's grid and alphabets; a
    // hand-built task whose ideal disagrees with them (a
    // 1,000,000,000-wide task carrying a 2-wide ideal, ink in an
    // undeclared colour, a constrained symbol outside the
    // stated list) previously passed correspondence outright,
    // because only the text was compared with itself.
    if task.ideal.width != task.width
        || task.ideal.height != task.height
        || task.ideal.cells.len() != task.height
        || task.ideal.cells.iter().any(|row| row.len() != task.width)
    {
        mismatches.push(format!(
            "ideal drawing is {}x{} but the task grid is {}x{}",
            task.ideal.width, task.ideal.height, task.width, task.height
        ));
    }
    for block in task.ideal.cells.iter().flatten().filter_map(|c| c.as_ref()) {
        if !task.allowed_colors.contains(&block.color) {
            mismatches.push(format!(
                "ideal uses colour {:?} outside the stated colours",
                block.color
            ));
            break;
        }
        if task.symbol_mode == "constrained" && !task.allowed_symbols.contains(&block.symbol) {
            mismatches.push(format!(
                "ideal uses symbol {:?} outside the stated symbols",
                block.symbol
            ));
            break;
        }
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
            // Former implicit semantics are now stated literally,
            // so no semantic gap remains.
            assert!(report.gaps.is_empty(), "{:?}", report.gaps);
            assert!(task.prompt.contains("base shape family is rectangle solid"));
            assert!(task.prompt.contains("complete specification"));
            assert!(!task.prompt.contains("The shape is a rectangle solid"));
            assert!(task
                .prompt
                .contains("empty cells are not constrained by this rule"));
            assert!(task.prompt.contains("rounded half up"));
            assert!(task.prompt.contains("same row, one or two cells"));
            assert!(task
                .prompt
                .contains("does not forbid filled cells elsewhere"));
            // The scored answer format is stated and required:
            // stripping it (the pre-2026-12-20 wording) or
            // restating a different form must not parse.
            assert!(task.prompt.contains("colour=symbol"));
            let stripped = task
                .prompt
                .strip_suffix(&format!(
                    " {}",
                    answer_format_sentence(task.width, task.height)
                ))
                .unwrap();
            assert!(parse_prompt(stripped).is_err());
            let wrong_form = format!("{stripped} Answer in any form you like.");
            assert!(parse_prompt(&wrong_form).is_err());
        }
    }

    #[test]
    fn percentage_op_is_stated_and_round_trips() {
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
        assert!(report.passed(), "{:?}", report.mismatches);
        assert!(report.gaps.is_empty());
        assert!(task.prompt.contains("is at least 50 percent"));
        assert!(task.prompt.contains("rounded half up"));
    }

    #[test]
    fn mutation_attack_never_silently_accepts() {
        let task = task_with(all_kind_rules(), "constrained", true);
        let report = mutate_prompt_attack(&task, 42, 400);
        assert!(report.passed(), "{:?}", report.silent_acceptances);
        assert_eq!(report.rejected + report.canonical_other, 400);
        assert!(report.rejected > 200, "parser too lax: {report:?}");
    }

    #[test]
    fn corrupt_inputs_fail_closed_not_panic() {
        // Zero-size AST renders without underflow and does not
        // parse back as a valid prompt.
        let ast = PromptAst {
            width: 0,
            height: 0,
            shape_kind: "line".into(),
            symbol_mode: "constrained".into(),
            allowed_symbols: Some(vec!["*".into()]),
            allowed_colors: vec!["red".into()],
            rules: vec![],
            unique_claim: false,
        };
        assert!(parse_prompt(&render_ast(&ast)).is_err());
        // Empty/duplicate alphabet entries are rejected.
        let task = task_with(all_kind_rules(), "constrained", true);
        let text = prompt(&task);
        let empty_symbols = text.replace("symbols: *, #.", "symbols: .");
        assert!(parse_prompt(&empty_symbols).is_err(), "{empty_symbols}");
        let dup_colors = text.replace("colours: red, blue.", "colours: red, red.");
        assert!(parse_prompt(&dup_colors).is_err(), "{dup_colors}");
        // Hand-built zero-width / bogus-rule tasks: correspondence
        // fails, never panics.
        let mut bad = task.clone();
        bad.width = 0;
        assert!(!check_correspondence(&bad).passed());
        bad.width = 3;
        bad.rules = vec![Rule {
            kind: "bogus".into(),
            params: vec![],
        }];
        assert!(!check_correspondence(&bad).passed());
    }

    #[test]
    fn corrupt_domains_and_ideal_mismatch_fail_closed() {
        // 2026-12-20 second audit: each of these previously
        // parsed and rendered back byte-for-byte (silent
        // acceptance) or passed correspondence outright.
        let task = task_with(all_kind_rules(), "constrained", true);
        let text = prompt(&task);
        for mutated in [
            text.replace("Draw on a 3 by 2", "Draw on a +3 by 2"),
            text.replace(
                "Exactly 1 blocks hold symbol *",
                "Exactly abc blocks hold symbol *",
            ),
            text.replace(
                "Exactly 1 blocks hold symbol *",
                "Exactly +1 blocks hold symbol *",
            ),
            text.replace(
                "Exactly 1 blocks hold symbol *",
                "Exactly 01 blocks hold symbol *",
            ),
            text.replace(
                "symmetric across both the vertical and horizontal axes",
                "symmetric across the diagonal axis",
            ),
            text.replace(
                "blocks holding color red is exactly",
                "blocks holding banana red is exactly",
            ),
        ] {
            assert!(parse_prompt(&mutated).is_err(), "{mutated}");
        }
        // A task whose ideal disagrees with its stated grid or
        // alphabets does not pass correspondence.
        let mut huge = task.clone();
        huge.width = 1_000_000_000;
        huge.prompt = String::new();
        assert!(!check_correspondence(&huge).passed());
        let mut undeclared = task.clone();
        undeclared.allowed_colors = vec!["blue".into()];
        undeclared.prompt = String::new();
        assert!(!check_correspondence(&undeclared).passed());
        // D2 planted: empty stored prompt fails correspondence
        // (previously vacuously equal).
        let mut no_prompt = task.clone();
        no_prompt.prompt = String::new();
        let report = check_correspondence(&no_prompt);
        assert!(!report.passed());
        assert!(!report.stored_prompt_equal);
        assert!(
            report.mismatches.iter().any(|m| m.contains("empty")),
            "{:?}",
            report.mismatches
        );
        // The unmutated task still passes exactly.
        assert!(check_correspondence(&task).passed());
    }
}
