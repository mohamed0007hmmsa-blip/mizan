//! Semantic drawing tasks: port of `engine/semantic.py`.
//!
//! A semantic task asks a question whose ANSWER must be drawn
//! (compute 47 + 58 and draw the result; draw the Arabic letter
//! ي isolated, body `=`, dots `-` on one row below; draw a word
//! as glyphs). Construction is witness-first from the canonical
//! glyph table; the prompt states the question and public
//! conditions, never the answer. `Task.rules` holds the
//! engine-private constraint set pinning the ideal;
//! `unique=True` only when `prove_unique` certification ran and
//! passed. Public conditions alone do NOT uniquely determine the
//! glyph (stated in Python, preserved here).
//!
//! DEFERRED: `engine/custom.py` custom-question tasks (being built
//! in parallel in Python) are not ported yet; see README.

use engine_core::blocks::{is_valid_token, Block, Drawing};
use engine_core::program::{Rule, Task};
use engine_core::py_repr_str;
use engine_core::pyset::CellSet;
use engine_uniqueness::propagate::prove_unique;
use engine_verify::verify::{verify_drawing, WriteResult};
use std::time::Instant;

/// Composed glyph cells with their (width, height) in pixels.
pub type ComposedCells = (Vec<((usize, usize), char)>, usize, usize);

/// Rendered text drawing with its inclusive bounding box.
pub type RenderedText = (Drawing, (usize, usize, usize, usize));

/// Digit glyphs.
pub const DIGIT_GLYPHS: &[(&str, &[&str])] = &[
    (
        "0",
        &[
            ".###.", "#...#", "#..##", "#.#.#", "##..#", "#...#", ".###.",
        ],
    ),
    (
        "1",
        &[
            "..#..", ".##..", "..#..", "..#..", "..#..", "..#..", ".###.",
        ],
    ),
    (
        "2",
        &[
            ".###.", "#...#", "....#", "...#.", "..#..", ".#...", "#####",
        ],
    ),
    (
        "3",
        &[
            "#####", "...#.", "..#..", "...#.", "....#", "#...#", ".###.",
        ],
    ),
    (
        "4",
        &[
            "...#.", "..##.", ".#.#.", "#..#.", "#####", "...#.", "...#.",
        ],
    ),
    (
        "5",
        &[
            "#####", "#....", "####.", "....#", "....#", "#...#", ".###.",
        ],
    ),
    (
        "6",
        &[
            "..#..", ".#...", "#....", "####.", "#...#", "#...#", ".###.",
        ],
    ),
    (
        "7",
        &[
            "#####", "....#", "...#.", "..#..", "..#..", "..#..", "..#..",
        ],
    ),
    (
        "8",
        &[
            ".###.", "#...#", "#...#", ".###.", "#...#", "#...#", ".###.",
        ],
    ),
    (
        "9",
        &[
            ".###.", "#...#", "#...#", ".####", "....#", "...#.", "..#..",
        ],
    ),
];

/// Latin glyphs.
pub const LATIN_GLYPHS: &[(&str, &[&str])] = &[
    (
        "A",
        &[
            ".###.", "#...#", "#...#", "#####", "#...#", "#...#", "#...#",
        ],
    ),
    (
        "B",
        &[
            "####.", "#...#", "#...#", "####.", "#...#", "#...#", "####.",
        ],
    ),
    (
        "C",
        &[
            ".###.", "#...#", "#....", "#....", "#....", "#...#", ".###.",
        ],
    ),
    (
        "D",
        &[
            "###..", "#..#.", "#...#", "#...#", "#...#", "#..#.", "###..",
        ],
    ),
    (
        "E",
        &[
            "#####", "#....", "#....", "####.", "#....", "#....", "#####",
        ],
    ),
    (
        "F",
        &[
            "#####", "#....", "#....", "####.", "#....", "#....", "#....",
        ],
    ),
    (
        "G",
        &[
            ".###.", "#...#", "#....", "#.###", "#...#", "#...#", ".###.",
        ],
    ),
    (
        "H",
        &[
            "#...#", "#...#", "#...#", "#####", "#...#", "#...#", "#...#",
        ],
    ),
    (
        "I",
        &[
            ".###.", "..#..", "..#..", "..#..", "..#..", "..#..", ".###.",
        ],
    ),
    (
        "J",
        &[
            "..###", "...#.", "...#.", "...#.", "...#.", "#..#.", ".##..",
        ],
    ),
    (
        "K",
        &[
            "#...#", "#..#.", "#.#..", "##...", "#.#..", "#..#.", "#...#",
        ],
    ),
    (
        "L",
        &[
            "#....", "#....", "#....", "#....", "#....", "#....", "#####",
        ],
    ),
    (
        "M",
        &[
            "#...#", "##.##", "#.#.#", "#.#.#", "#...#", "#...#", "#...#",
        ],
    ),
    (
        "N",
        &[
            "#...#", "##..#", "#.#.#", "#..##", "#...#", "#...#", "#...#",
        ],
    ),
    (
        "O",
        &[
            ".###.", "#...#", "#...#", "#...#", "#...#", "#...#", ".###.",
        ],
    ),
    (
        "P",
        &[
            "####.", "#...#", "#...#", "####.", "#....", "#....", "#....",
        ],
    ),
    (
        "Q",
        &[
            ".###.", "#...#", "#...#", "#...#", "#.#.#", "#..#.", ".##.#",
        ],
    ),
    (
        "R",
        &[
            "####.", "#...#", "#...#", "####.", "#.#..", "#..#.", "#...#",
        ],
    ),
    (
        "S",
        &[
            ".####", "#....", "#....", ".###.", "....#", "....#", "####.",
        ],
    ),
    (
        "T",
        &[
            "#####", "..#..", "..#..", "..#..", "..#..", "..#..", "..#..",
        ],
    ),
    (
        "U",
        &[
            "#...#", "#...#", "#...#", "#...#", "#...#", "#...#", ".###.",
        ],
    ),
    (
        "V",
        &[
            "#...#", "#...#", "#...#", "#...#", "#...#", ".#.#.", "..#..",
        ],
    ),
    (
        "W",
        &[
            "#...#", "#...#", "#...#", "#.#.#", "#.#.#", "##.##", "#...#",
        ],
    ),
    (
        "X",
        &[
            "#...#", ".#.#.", "..#..", "..#..", "..#..", ".#.#.", "#...#",
        ],
    ),
    (
        "Y",
        &[
            "#...#", "#...#", ".#.#.", "..#..", "..#..", "..#..", "..#..",
        ],
    ),
    (
        "Z",
        &[
            "#####", "....#", "...#.", "..#..", ".#...", "#....", "#####",
        ],
    ),
    (
        " ",
        &[
            ".....", ".....", ".....", ".....", ".....", ".....", ".....",
        ],
    ),
    (
        "-",
        &[
            ".....", ".....", ".....", "#####", ".....", ".....", ".....",
        ],
    ),
    (
        "+",
        &[
            ".....", "..#..", "..#..", "#####", "..#..", "..#..", ".....",
        ],
    ),
];

/// Arabic glyph table.
pub const ARABIC_GLYPH_TABLE: &[(&str, &[&str])] = &[
    (
        "ا",
        &[
            "...#...", "...#...", "...#...", "...#...", "...#...", "...#...", "...#...", "..##...",
            ".......",
        ],
    ),
    (
        "ب",
        &[
            ".......", ".......", ".......", "#.....#", "#.....#", ".#...#.", "..###..", ".......",
            "...o...",
        ],
    ),
    (
        "ت",
        &[
            "..o.o..", ".......", ".......", "#.....#", "#.....#", ".#...#.", "..###..", ".......",
            ".......",
        ],
    ),
    (
        "ث",
        &[
            "..o.o..", "...o...", ".......", "#.....#", "#.....#", ".#...#.", "..###..", ".......",
            ".......",
        ],
    ),
    (
        "ج",
        &[
            ".......", "..###..", ".#...#.", "......#", ".....#.", "....#..", "...#...", "..#....",
            "...o...",
        ],
    ),
    (
        "ح",
        &[
            ".......", "..###..", ".#...#.", "......#", ".....#.", "....#..", "...#...", "..#....",
            ".......",
        ],
    ),
    (
        "د",
        &[
            ".......", "....##.", "...#..#", "..#...#", ".#....#", "#.....#", "##....#", ".......",
            ".......",
        ],
    ),
    (
        "ر",
        &[
            ".......", "......#", ".....#.", "....#..", "...#...", "..#....", ".#.....", "#......",
            ".......",
        ],
    ),
    (
        "س",
        &[
            ".......", ".......", "#.#.#..", "#.#.#..", "#.#.#.#", "#####.#", "....###", ".......",
            ".......",
        ],
    ),
    (
        "ش",
        &[
            "..o.o..", "...o...", "#.#.#..", "#.#.#..", "#.#.#.#", "#####.#", "....###", ".......",
            ".......",
        ],
    ),
    (
        "ص",
        &[
            ".......", "..###..", ".#...#.", "..###..", ".#.....", "#......", "#######", ".......",
            ".......",
        ],
    ),
    (
        "ط",
        &[
            "...#...", "...#...", "..###..", ".#...#.", "..###..", ".#.....", "#######", ".......",
            ".......",
        ],
    ),
    (
        "ع",
        &[
            ".......", "...##..", "..#..#.", "...##..", "..#....", ".#.....", "#......", ".#####.",
            ".......",
        ],
    ),
    (
        "ف",
        &[
            "...o...", ".......", "..###..", ".#...#.", "..###.#", "......#", "#######", ".......",
            ".......",
        ],
    ),
    (
        "ق",
        &[
            "..o.o..", ".......", "..###..", ".#...#.", "..###..", "#.....#", "#.....#", ".#...#.",
            "..###..",
        ],
    ),
    (
        "ك",
        &[
            "......#", "......#", ".....##", "....#.#", "...#..#", "..#...#", ".#....#", "#######",
            ".......",
        ],
    ),
    (
        "ل",
        &[
            "......#", "......#", "......#", "......#", "......#", "#.....#", "#.....#", ".#####.",
            ".......",
        ],
    ),
    (
        "م",
        &[
            ".......", "..###..", ".#...#.", "..###..", "...#...", "...#...", "...#...", "..#....",
            ".#.....",
        ],
    ),
    (
        "ن",
        &[
            ".......", "#.....#", "#.....#", "#..o..#", "#.....#", ".#...#.", "..###..", ".......",
            ".......",
        ],
    ),
    (
        "ه",
        &[
            ".......", "..###..", ".#...#.", "#.....#", "#.....#", ".#...#.", "..###..", ".......",
            ".......",
        ],
    ),
    (
        "و",
        &[
            ".......", "..###..", ".#...#.", "..###..", "....#..", "...#...", "..#....", ".#.....",
            ".......",
        ],
    ),
    (
        "ي",
        &[
            "......#", "......#", "#.....#", "#.....#", "#.....#", ".#...#.", "..###..", ".......",
            "..o.o..",
        ],
    ),
];

/// Arabic glyph characters in table order (Python `ARABIC_GLYPHS`).
pub fn arabic_glyphs() -> Vec<&'static str> {
    ARABIC_GLYPH_TABLE.iter().map(|(ch, _)| *ch).collect()
}

/// All glyph characters in Python `GLYPHS` order (digits, Latin,
/// Arabic -- dict merge order).
pub fn glyph_chars() -> Vec<&'static str> {
    DIGIT_GLYPHS
        .iter()
        .chain(LATIN_GLYPHS.iter())
        .chain(ARABIC_GLYPH_TABLE.iter())
        .map(|(ch, _)| *ch)
        .collect()
}

/// Canonical bitmap rows for one character. Err for a character
/// with no canonical glyph -- never substitutes.
pub fn glyph_rows(ch: &str) -> Result<&'static [&'static str], String> {
    for table in [DIGIT_GLYPHS, LATIN_GLYPHS, ARABIC_GLYPH_TABLE] {
        for (c, rows) in table {
            if *c == ch {
                return Ok(rows);
            }
        }
    }
    Err(format!("no canonical glyph for {}", py_repr_str(ch)))
}

fn is_arabic(text: &str) -> bool {
    text.chars()
        .any(|ch| ARABIC_GLYPH_TABLE.iter().any(|(c, _)| c.starts_with(ch)))
}

const PLAIN_ALIASES: [(&str, &str); 5] = [
    ("=", "eq"),
    (",", "comma"),
    (":", "colon"),
    (";", "semi"),
    ("|", "pipe"),
];

fn internal_token(plain: &str) -> Result<String, String> {
    if is_valid_token(plain) {
        return Ok(plain.to_string());
    }
    for (k, v) in PLAIN_ALIASES {
        if k == plain {
            return Ok(v.to_string());
        }
    }
    Err(format!(
        "symbol {} cannot be an engine token",
        py_repr_str(plain)
    ))
}

/// Compose answer text into ink cells at integer scale. Returns
/// `(cells, width, height)`; cells are `((x, y), ink)` in Python
/// dict insertion order, ink '#' body or 'o' dot. Arabic text is
/// laid out right-to-left; glyphs are never mirrored; different
/// glyph heights are bottom-aligned.
pub fn compose_text(text: &str, scale: usize, spacing: usize) -> Result<ComposedCells, String> {
    if text.is_empty() {
        return Err("cannot compose empty text".into());
    }
    if scale < 1 {
        return Err("scale >= 1 and spacing >= 0 required".into());
    }
    let chars: Vec<String> = text.chars().map(|c| c.to_string()).collect();
    let mut rows_list: Vec<&[&str]> = Vec::new();
    for ch in &chars {
        rows_list.push(glyph_rows(ch)?);
    }
    let height_px = rows_list.iter().map(|r| r.len()).max().unwrap();
    let widths: Vec<usize> = rows_list.iter().map(|r| r[0].chars().count()).collect();
    let width_px: usize = widths.iter().sum::<usize>() + spacing * (chars.len() - 1);
    let mut order: Vec<usize> = (0..chars.len()).collect();
    if is_arabic(text) {
        order.reverse();
    }
    let mut cells: Vec<((usize, usize), char)> = Vec::new();
    let mut x_px = 0usize;
    for idx in order {
        let rows = rows_list[idx];
        let y_off = height_px - rows.len();
        for (gy, row) in rows.iter().enumerate() {
            for (gx, ink) in row.chars().enumerate() {
                if ink == '.' {
                    continue;
                }
                for dy in 0..scale {
                    for dx in 0..scale {
                        cells.push((((x_px + gx) * scale + dx, (y_off + gy) * scale + dy), ink));
                    }
                }
            }
        }
        x_px += widths[idx] + spacing;
    }
    Ok((cells, width_px * scale, height_px * scale))
}

/// Ideal drawing of `text` centred in a width x height grid, with
/// inclusive bbox of the composed glyph block. Err if it does not
/// fit -- never clips.
// Signature mirrors the Python function parameter-for-parameter.
#[allow(clippy::too_many_arguments)]
pub fn render_text_drawing(
    text: &str,
    width: usize,
    height: usize,
    scale: usize,
    symbol: &str,
    dot_symbol: Option<&str>,
    color: &str,
    spacing: usize,
) -> Result<RenderedText, String> {
    let (cells, cw, ch) = compose_text(text, scale, spacing)?;
    if cw > width || ch > height {
        return Err(format!(
            "text {} at scale {scale} needs {cw}x{ch}, grid is {width}x{height}",
            py_repr_str(text)
        ));
    }
    let (ox, oy) = ((width - cw) / 2, (height - ch) / 2);
    let blocks: Vec<Block> = cells
        .into_iter()
        .map(|((x, y), ink)| {
            let sym = if ink == '#' {
                symbol
            } else {
                dot_symbol.unwrap_or(symbol)
            };
            Block::new(ox + x, oy + y, color, sym)
        })
        .collect();
    let drawing = Drawing::from_cells(width, height, blocks);
    Ok((drawing, (ox, oy, ox + cw - 1, oy + ch - 1)))
}

fn exclusion_cover(filled: &CellSet, width: i64, height: i64) -> Vec<Rule> {
    // Same merged-column cover as drawing::prop_exclusion_cover_rules
    // (kept local to mirror semantic.py's own _exclusion_cover).
    let mut comp: Vec<Vec<(i64, i64)>> = Vec::new();
    for x in 0..width {
        let mut intervals: Vec<(i64, i64)> = Vec::new();
        for y in 0..height {
            if filled.contains(&(x, y)) {
                continue;
            }
            if let Some(last) = intervals.last_mut() {
                if y == last.1 + 1 {
                    last.1 = y;
                    continue;
                }
            }
            intervals.push((y, y));
        }
        comp.push(intervals);
    }
    let mut rules = Vec::new();
    let mut x = 0i64;
    while x < width {
        let mut x1 = x;
        while x1 + 1 < width && comp[(x1 + 1) as usize] == comp[x as usize] {
            x1 += 1;
        }
        for &(y0, y1) in &comp[x as usize] {
            rules.push(Rule::from_pairs(
                "exclusion",
                &[
                    ("x0", &x.to_string()),
                    ("y0", &y0.to_string()),
                    ("x1", &x1.to_string()),
                    ("y1", &y1.to_string()),
                ],
            ));
        }
        x = x1 + 1;
    }
    rules
}

fn private_rules(ideal: &Drawing, color: &str) -> Vec<Rule> {
    let filled: CellSet = ideal
        .filled_cells()
        .iter()
        .map(|b| (b.x as i64, b.y as i64))
        .collect();
    let mut rules = exclusion_cover(&filled, ideal.width as i64, ideal.height as i64);
    rules.push(Rule::from_pairs(
        "equal_division",
        &[
            ("target", "color"),
            ("values", color),
            ("each", &ideal.n_filled().to_string()),
        ],
    ));
    for sym in ideal.symbols_used() {
        rules.push(Rule::from_pairs(
            "count",
            &[
                ("target", "symbol"),
                ("value", &sym),
                ("n", &ideal.count_by_symbol(&sym).to_string()),
                ("op", "=="),
            ],
        ));
    }
    let used = ideal.symbols_used();
    if used.len() > 1 {
        // Python min(used, key=count_by_symbol): first minimum wins.
        let mut minority = used[0].clone();
        for sym in &used[1..] {
            if ideal.count_by_symbol(sym) < ideal.count_by_symbol(&minority) {
                minority = sym.clone();
            }
        }
        for b in ideal.filled_cells() {
            if b.symbol == minority {
                rules.push(Rule::from_pairs(
                    "position",
                    &[
                        ("x", &b.x.to_string()),
                        ("y", &b.y.to_string()),
                        ("color", &b.color.clone()),
                        ("symbol", &b.symbol.clone()),
                    ],
                ));
            }
        }
    }
    rules
}

/// Semantic diagnostics alongside the engine WriteResult.
#[derive(Clone, Debug)]
pub struct SemanticResult {
    /// WRITE verification result.
    pub write: WriteResult,
    /// Classification tag.
    pub classification: String,
    /// Decoded text.
    pub decoded_text: Option<String>,
    /// Decode distance.
    pub decode_distance: Option<usize>,
    /// Whether the semantic answer is correct.
    pub semantic_correct: bool,
    /// Form issues found in the answer.
    pub form_issues: Vec<String>,
}

impl SemanticResult {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let decoded = match &self.decoded_text {
            Some(t) => engine_core::json_str(t),
            None => "null".to_string(),
        };
        let distance = match self.decode_distance {
            Some(d) => d.to_string(),
            None => "null".to_string(),
        };
        let issues: Vec<String> = self
            .form_issues
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        format!(
            "{{\"classification\": {}, \"decoded_text\": {}, \"decode_distance\": {}, \"semantic_correct\": {}, \"form_issues\": [{}], \"write\": {}}}",
            engine_core::json_str(&self.classification),
            decoded,
            distance,
            self.semantic_correct,
            issues.join(", "),
            self.write.to_json()
        )
    }
}

/// One semantic drawing task: engine Task + semantic spec.
/// `answer_text`/`candidates` are engine-private; `prompt()` is
/// the only text a model sees and never states the answer.
#[derive(Clone, Debug)]
pub struct SemanticTask {
    /// The underlying task.
    pub task: Task,
    /// Kind tag.
    pub kind: String,
    /// Question text.
    pub question: String,
    /// Correct answer text (engine-private; never in the prompt).
    pub answer_text: String,
    /// Candidate answers.
    pub candidates: Vec<String>,
    /// Drawing symbol.
    pub symbol: String,
    /// Dot symbol, when the glyph has dots.
    pub dot_symbol: Option<String>,
    /// Colour name.
    pub color: String,
    /// Glyph scale factor.
    pub scale: usize,
    /// Inclusive bounding box (x0, y0, x1, y1).
    pub bbox: (usize, usize, usize, usize),
    /// Whether the filled-cell count is stated publicly in the prompt.
    pub public_count: bool,
    /// Internal (non-plain) symbol token.
    pub internal_symbol: String,
    /// Internal dot token, when present.
    pub internal_dot: Option<String>,
}

impl SemanticTask {
    /// Prompt text sent to the model.
    pub fn prompt(&self) -> &str {
        &self.task.prompt
    }
    /// Ideal (reference) drawing.
    pub fn ideal(&self) -> &Drawing {
        &self.task.ideal
    }
    /// Ideal drawing for a candidate answer.
    pub fn candidate_ideal(&self, text: &str) -> Result<Drawing, String> {
        let (drawing, _) = render_text_drawing(
            text,
            self.task.width,
            self.task.height,
            self.scale,
            &self.internal_symbol,
            self.internal_dot.as_deref(),
            &self.color,
            1,
        )?;
        Ok(drawing)
    }

    /// Score a plain-grid answer. Classification separates
    /// semantic from drawing quality (correct-perfect /
    /// correct-imperfect / wrong-perfect / wrong-imperfect /
    /// undecodable).
    pub fn verify_semantic_answer(&self, answer: &str) -> SemanticResult {
        let (width, height) = (self.task.width, self.task.height);
        let trimmed = answer.trim_matches('\n');
        let lines: Vec<&str> = trimmed
            .split('\n')
            .map(|ln| ln.strip_suffix('\n').unwrap_or(ln))
            .collect();
        let mut issues: Vec<String> = Vec::new();
        if lines.len() != height {
            issues.push(format!(
                "answer has {} lines, expected {height}",
                lines.len()
            ));
        }
        let mut blocks: Vec<Block> = Vec::new();
        for (y, line) in lines.iter().take(height).enumerate() {
            let line_chars: Vec<char> = line.chars().collect();
            if line_chars.len() != width {
                issues.push(format!(
                    "line {y} has {} cells, expected {width}",
                    line_chars.len()
                ));
            }
            for (x, ch) in line_chars.iter().take(width).enumerate() {
                if *ch == '.' {
                    continue;
                }
                let ch_s = ch.to_string();
                let allowed =
                    ch_s == self.symbol || self.dot_symbol.as_deref() == Some(ch_s.as_str());
                if !allowed {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} not allowed",
                        py_repr_str(&ch_s)
                    ));
                    continue;
                }
                let token = if ch_s == self.symbol {
                    self.internal_symbol.clone()
                } else {
                    self.internal_dot.clone().unwrap_or_default()
                };
                blocks.push(Block::new(x, y, self.color.clone(), token));
            }
        }
        let drawing = Drawing::from_cells(width, height, blocks);
        let mut write = verify_drawing(&self.task, &drawing);
        if !issues.is_empty() {
            write.verdict = 0.0;
            write.result = 0.0;
            let mut form_issues = issues.clone();
            form_issues.extend(write.form_issues.iter().cloned());
            write.form_issues = form_issues;
            write.form_issue_count = write.form_issues.len();
            write.form_score = 0.0f64.max(1.0 - issues.len() as f64 / 1.max(height) as f64);
        }
        let (decoded, distance) = decode_semantic(self, &drawing);
        let semantic_correct = decoded.as_deref() == Some(self.answer_text.as_str());
        let classification = if drawing == *self.ideal() && issues.is_empty() {
            "correct-perfect"
        } else if decoded.is_none() {
            "undecodable"
        } else if semantic_correct {
            "correct-imperfect"
        } else if distance == Some(0) {
            "wrong-perfect"
        } else {
            "wrong-imperfect"
        };
        SemanticResult {
            write,
            classification: classification.to_string(),
            decoded_text: decoded,
            decode_distance: distance,
            semantic_correct,
            form_issues: issues,
        }
    }
}

/// Nearest candidate answer ideal by cell difference. `(None,
/// distance)` on a tie or when too far to attribute intent.
pub fn decode_semantic(sem: &SemanticTask, drawing: &Drawing) -> (Option<String>, Option<usize>) {
    let diff = |a: &Drawing, b: &Drawing| -> usize {
        let mut n = 0;
        for y in 0..a.height {
            for x in 0..a.width {
                if a.cells[y][x] != b.cells[y][x] {
                    n += 1;
                }
            }
        }
        n
    };
    let mut scored: Vec<(usize, String)> = Vec::new();
    for text in &sem.candidates {
        if let Ok(cand) = sem.candidate_ideal(text) {
            scored.push((diff(drawing, &cand), text.clone()));
        }
    }
    if scored.is_empty() {
        return (None, None);
    }
    scored.sort();
    let (best_dist, best_text) = scored[0].clone();
    if scored.len() > 1 && scored[1].0 == best_dist && scored[1].1 != best_text {
        return (None, Some(best_dist));
    }
    if best_dist > 4.max(sem.ideal().n_filled() / 2) {
        return (None, Some(best_dist));
    }
    (Some(best_text), Some(best_dist))
}

/// Plain-format rows of the ideal drawing.
pub fn plain_rows(sem: &SemanticTask) -> Vec<String> {
    sem.ideal()
        .cells
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| match cell {
                    None => ".".to_string(),
                    Some(b) => {
                        if b.symbol == sem.internal_symbol {
                            sem.symbol.clone()
                        } else if sem.internal_dot.as_deref() == Some(b.symbol.as_str())
                            && sem.dot_symbol.is_some()
                        {
                            sem.dot_symbol.clone().unwrap()
                        } else {
                            b.symbol.clone()
                        }
                    }
                })
                .collect::<Vec<_>>()
                .join("")
        })
        .collect()
}

/// Prompt leak audit: the answer must not appear in the prompt.
pub fn leak_check(sem: &SemanticTask) -> Vec<String> {
    let mut leaks = Vec::new();
    let prompt = sem.prompt();
    if sem.kind == "arithmetic" {
        // re.search(rf"(?<!\d){escape(answer)}(?!\d)", prompt)
        let answer = &sem.answer_text;
        let bytes: Vec<char> = prompt.chars().collect();
        let ans: Vec<char> = answer.chars().collect();
        let mut found = false;
        if !ans.is_empty() && ans.len() <= bytes.len() {
            for i in 0..=(bytes.len() - ans.len()) {
                if bytes[i..i + ans.len()] == ans[..] {
                    let before_ok = i == 0 || !bytes[i - 1].is_ascii_digit();
                    let after_ok =
                        i + ans.len() == bytes.len() || !bytes[i + ans.len()].is_ascii_digit();
                    if before_ok && after_ok {
                        found = true;
                        break;
                    }
                }
            }
        }
        if found {
            leaks.push(format!("answer {} appears in prompt", py_repr_str(answer)));
        }
    }
    for row in plain_rows(sem) {
        if !row.trim_matches('.').is_empty() && prompt.contains(&row) {
            leaks.push("ideal row appears in prompt".to_string());
            break;
        }
    }
    leaks
}

// ---------------------------------------------------------------------------
// Generators
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
/// Semantic options record (see the module documentation).
pub struct SemanticOptions {
    /// Drawing symbol.
    pub symbol: Option<String>,
    /// Dot symbol, when the glyph has dots.
    pub dot_symbol: Option<Option<String>>,
    /// Colour name.
    pub color: String,
    /// Glyph scale factor.
    pub scale: Option<usize>,
    /// Grid width in cells.
    pub width: Option<usize>,
    /// Grid height in cells.
    pub height: Option<usize>,
    /// Padding in cells.
    pub padding: usize,
    /// Seed for the deterministic generator (same seed, same task).
    pub seed: u64,
    /// Whether the filled-cell count is stated publicly in the prompt.
    pub public_count: bool,
    /// Whether to certify uniqueness before issuing.
    pub certify: bool,
}

impl Default for SemanticOptions {
    fn default() -> Self {
        SemanticOptions {
            symbol: None,
            dot_symbol: None,
            color: "red".to_string(),
            scale: None,
            width: None,
            height: None,
            padding: 2,
            seed: 0,
            public_count: true,
            certify: true,
        }
    }
}

// Signature mirrors the Python original parameter-for-parameter;
// grouping into a struct would diverge from the ported API.
#[allow(clippy::too_many_arguments)]
fn build_semantic_task(
    kind: &str,
    question: String,
    answer_text: String,
    candidates: Vec<String>,
    width: usize,
    height: usize,
    scale: usize,
    symbol: &str,
    dot_symbol: Option<&str>,
    color: &str,
    seed: u64,
    public_count: bool,
    certify: bool,
    extra_prompt: &str,
) -> Result<SemanticTask, String> {
    let internal_symbol = internal_token(symbol)?;
    let internal_dot = match dot_symbol {
        Some(d) => Some(internal_token(d)?),
        None => None,
    };
    let (ideal, bbox) = render_text_drawing(
        &answer_text,
        width,
        height,
        scale,
        &internal_symbol,
        internal_dot.as_deref(),
        color,
        1,
    )?;
    let rules = private_rules(&ideal, color);
    let mut symbol_set: Vec<String> = vec![internal_symbol.clone()];
    if let Some(d) = &internal_dot {
        if !symbol_set.contains(d) {
            symbol_set.push(d.clone());
        }
    }
    symbol_set.sort();
    let symbols = symbol_set;
    let mut unique = false;
    let mut method = "semantic-construction".to_string();
    let mut detail = "ideal correct by construction; semantic uniqueness by answer uniqueness + glyph injectivity; private constraints pin the ideal; public conditions alone do not (see module docstring)".to_string();
    if certify {
        let t0 = Instant::now();
        let result = prove_unique(
            &rules,
            &ideal,
            width,
            height,
            &[color.to_string()],
            &symbols,
            true,
        );
        if result.status == "proven" {
            unique = true;
            method = "propagation(private-constraints)".to_string();
            detail += &format!(
                "; prove_unique certified in {:.2}s",
                t0.elapsed().as_secs_f64()
            );
        } else {
            detail += &format!(
                "; prove_unique status={} (not certified at this size)",
                result.status
            );
        }
    }
    let (x0, y0, x1, y1) = bbox;
    let mut sym_text = format!("only the symbol {}", py_repr_str(symbol));
    if let Some(d) = dot_symbol {
        sym_text += &format!(" for the body and {} for dots", py_repr_str(d));
    }
    let mut sentences = vec![
        question.clone(),
        format!(
            "Draw your answer on a {width} by {height} grid, x from 0 to {} left to right, y from 0 to {} top to bottom, using {sym_text}.",
            width - 1,
            height - 1
        ),
        format!(
            "The drawing's bounding box is exactly x {x0} to {x1}, y {y0} to {y1}; every cell outside it is empty."
        ),
    ];
    if public_count {
        sentences.push(format!("Exactly {} cells are filled.", ideal.n_filled()));
    }
    if !extra_prompt.is_empty() {
        sentences.push(extra_prompt.to_string());
    }
    sentences.push(if let Some(d) = dot_symbol {
        format!(
            "Answer with exactly {height} lines of exactly {width} characters each: {} where a body cell is filled, {} where a dot cell is filled, '.' where a cell is empty. No other text.",
            py_repr_str(symbol),
            py_repr_str(d)
        )
    } else {
        format!(
            "Answer with exactly {height} lines of exactly {width} characters each: the filled symbol where a cell is filled, '.' where it is empty. No other text."
        )
    });
    let prompt = sentences.join(" ");
    let mut task = Task::new(
        format!("semantic-{kind}-{seed}"),
        seed,
        width,
        height,
        "irregular",
        "constrained",
        symbols,
        vec![color.to_string()],
        rules,
        ideal,
    );
    task.description = format!(
        "SEMANTIC {kind} answer={} scale={scale} bbox=({x0}, {y0}, {x1}, {y1})",
        py_repr_str(&answer_text)
    );
    task.prompt = prompt;
    task.unique = unique;
    task.uniqueness_method = method;
    task.uniqueness_detail = detail;
    task.position_rule_fraction = 0.0;
    task.global_only_unique = unique;
    let sem = SemanticTask {
        task,
        kind: kind.to_string(),
        question,
        answer_text,
        candidates,
        symbol: symbol.to_string(),
        dot_symbol: dot_symbol.map(|s| s.to_string()),
        color: color.to_string(),
        scale,
        bbox,
        public_count,
        internal_symbol,
        internal_dot,
    };
    let leaks = leak_check(&sem);
    if !leaks.is_empty() {
        return Err(format!("semantic task leaks: {leaks:?}"));
    }
    Ok(sem)
}

fn fit_grid(
    text: &str,
    scale: usize,
    width: Option<usize>,
    height: Option<usize>,
    padding: usize,
) -> Result<(usize, usize), String> {
    let (_, cw, ch) = compose_text(text, scale, 1)?;
    Ok((
        width.unwrap_or(cw + 2 * padding),
        height.unwrap_or(ch + 2 * padding),
    ))
}

/// Compute `a (op) b`, draw the result with only `symbol`
/// (defaults: symbol "+", scale 2 -- Python defaults).
pub fn generate_arithmetic_task(
    a: i64,
    b: i64,
    op: &str,
    opts: &SemanticOptions,
) -> Result<SemanticTask, String> {
    let result = match op {
        "+" => a + b,
        "-" => a - b,
        "*" => a * b,
        _ => return Err(format!("unsupported op {} (use +, -, *)", py_repr_str(op))),
    };
    if result < 0 {
        return Err(
            "negative results need a minus glyph task; choose operands with a non-negative result"
                .into(),
        );
    }
    let answer = result.to_string();
    let scale = opts.scale.unwrap_or(2);
    let (w, h) = fit_grid(&answer, scale, opts.width, opts.height, opts.padding)?;
    let mut cand_set: Vec<String> = Vec::new();
    for d in -12..=12i64 {
        if result + d >= 0 {
            let s = (result + d).to_string();
            if !cand_set.contains(&s) {
                cand_set.push(s);
            }
        }
    }
    if !cand_set.contains(&answer) {
        cand_set.push(answer.clone());
    }
    cand_set.sort_by_key(|s| (s.chars().count(), s.clone()));
    build_semantic_task(
        "arithmetic",
        format!("Compute {a} {op} {b}. Draw the result."),
        answer,
        cand_set,
        w,
        h,
        scale,
        opts.symbol.as_deref().unwrap_or("+"),
        None,
        &opts.color,
        opts.seed,
        opts.public_count,
        opts.certify,
        "",
    )
}

/// Draw one letter (defaults: symbol "=", dot "-", scale 3).
pub fn generate_glyph_task(ch: &str, opts: &SemanticOptions) -> Result<SemanticTask, String> {
    glyph_rows(ch)?;
    let in_arabic = ARABIC_GLYPH_TABLE.iter().any(|(c, _)| *c == ch);
    let script: Vec<String> = if in_arabic {
        arabic_glyphs().iter().map(|s| s.to_string()).collect()
    } else {
        glyph_chars()
            .into_iter()
            .filter(|c| {
                c.chars().all(|x| x.is_alphabetic())
                    && !ARABIC_GLYPH_TABLE.iter().any(|(a, _)| a == c)
            })
            .map(|s| s.to_string())
            .collect()
    };
    let name = if in_arabic {
        format!("the Arabic letter {} in its isolated form", py_repr_str(ch))
    } else {
        format!("the letter {}", py_repr_str(ch))
    };
    let scale = opts.scale.unwrap_or(3);
    let extra = if ch == "ي" {
        if scale == 1 {
            "The letter's two dots sit below the body, side by side on a single row.".to_string()
        } else {
            format!(
                "The letter's two dots sit below the body, side by side; at this scale each dot is a {scale} by {scale} block, so the dot ink spans {scale} rows."
            )
        }
    } else {
        String::new()
    };
    let (w, h) = fit_grid(ch, scale, opts.width, opts.height, opts.padding)?;
    let dot_symbol: Option<&str> = match &opts.dot_symbol {
        None => Some("-"),
        Some(None) => None,
        Some(Some(d)) => Some(d.as_str()),
    };
    build_semantic_task(
        "glyph",
        format!("Draw {name}."),
        ch.to_string(),
        script,
        w,
        h,
        scale,
        opts.symbol.as_deref().unwrap_or("="),
        dot_symbol,
        &opts.color,
        opts.seed,
        opts.public_count,
        opts.certify,
        &extra,
    )
}

/// Draw a word/number string as composed glyphs (defaults:
/// symbol "#", scale 2).
pub fn generate_word_task(word: &str, opts: &SemanticOptions) -> Result<SemanticTask, String> {
    if word.is_empty() {
        return Err("empty word".into());
    }
    for ch in word.chars() {
        glyph_rows(&ch.to_string())?;
    }
    let scale = opts.scale.unwrap_or(2);
    let (w, h) = fit_grid(word, scale, opts.width, opts.height, opts.padding)?;
    let dot_symbol: Option<&str> = match &opts.dot_symbol {
        None => None,
        Some(None) => None,
        Some(Some(d)) => Some(d.as_str()),
    };
    build_semantic_task(
        "word",
        format!("Draw the text {} as glyphs.", py_repr_str(word)),
        word.to_string(),
        vec![word.to_string()],
        w,
        h,
        scale,
        opts.symbol.as_deref().unwrap_or("#"),
        dot_symbol,
        &opts.color,
        opts.seed,
        opts.public_count,
        opts.certify,
        "",
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arithmetic_task() {
        let sem = generate_arithmetic_task(47, 58, "+", &SemanticOptions::default()).unwrap();
        assert_eq!(sem.answer_text, "105");
        assert!(leak_check(&sem).is_empty());
        assert!(!sem.prompt().contains("105"));
    }

    #[test]
    fn ya_glyph_dots_below() {
        let sem = generate_glyph_task("ي", &SemanticOptions::default()).unwrap();
        assert!(sem.prompt().contains("two dots sit below"));
        assert!(sem.prompt().contains("each dot is a 3 by 3 block"));
        assert!(sem.prompt().contains("dot ink spans 3 rows"));
        assert!(!sem.prompt().contains("on a single row"));
        assert!(sem.prompt().contains("where a body cell is filled"));
        assert!(sem.prompt().contains("where a dot cell is filled"));
        assert!(leak_check(&sem).is_empty());
        // Ideal answer drawn perfectly classifies correct-perfect.
        let rows = plain_rows(&sem).join("\n");
        let result = sem.verify_semantic_answer(&rows);
        assert_eq!(result.classification, "correct-perfect");
    }

    #[test]
    fn word_task() {
        let sem = generate_word_task("AB", &SemanticOptions::default()).unwrap();
        assert_eq!(sem.answer_text, "AB");
        assert!(leak_check(&sem).is_empty());
    }
}
