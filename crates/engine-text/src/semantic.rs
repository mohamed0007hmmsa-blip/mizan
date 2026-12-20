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
//! passed. Since the 2026-12-20 prompt fix the prompt also states
//! the composition conventions literally (composition block, not
//! ink bounding box; spacing, bottom alignment, scale, Arabic
//! right-to-left isolated forms, dot-symbol promise only when
//! dot ink exists, merged-dot rule for words), but public
//! conditions alone still do NOT uniquely determine the glyph:
//! the exact pixel shapes are a fixed-font convention the prompt
//! names ("conventional block-letter form") without embedding
//! the font table. See
//! `rust/research/semantic-prompt-fix-20261220.md`.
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
    // Plain-grid contract (2026-12-20 residual audit): the prompt
    // states exactly one character per cell, the stated symbol(s)
    // where filled and '.' where empty. A plain symbol must
    // therefore be exactly one character and must not be '.'
    // itself: '.' as body or dot symbol would make filled cells
    // indistinguishable from empty ones in both prompt and answer
    // (verify treats '.' as empty before any symbol comparison),
    // and a multi-character symbol can never appear in a
    // one-character cell (it could also collide with an alias
    // token, e.g. plain "eq" vs plain '='). Reject at
    // construction, for body and dot alike, whether or not the
    // dot symbol would ever be promised in the prompt.
    if plain == "." {
        return Err(format!(
            "symbol {} is the empty-cell marker and cannot be a drawing symbol",
            py_repr_str(plain)
        ));
    }
    if plain.chars().count() != 1 {
        return Err(format!(
            "symbol {} must be exactly one character in the plain grid format",
            py_repr_str(plain)
        ));
    }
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
    // Checked arithmetic + a cell cap (2026-12-20 residual): a
    // hand-built huge scale/spacing previously overflowed
    // (panic in debug, wrap in release) or looped scale^2 times
    // per ink cell until OOM. Generated scales are 1..=3.
    let overflow = || "composed text dimensions overflow".to_string();
    let width_px: usize = widths
        .iter()
        .try_fold(0usize, |acc, w| acc.checked_add(*w))
        .and_then(|sum| {
            spacing
                .checked_mul(chars.len() - 1)
                .and_then(|gap| sum.checked_add(gap))
        })
        .ok_or_else(overflow)?;
    let composed_w = width_px.checked_mul(scale).ok_or_else(overflow)?;
    let composed_h = height_px.checked_mul(scale).ok_or_else(overflow)?;
    let ink_cells: usize = rows_list
        .iter()
        .flat_map(|rows| rows.iter())
        .map(|row| row.chars().filter(|c| *c != '.').count())
        .sum();
    let total_cells = ink_cells
        .checked_mul(scale)
        .and_then(|n| n.checked_mul(scale))
        .ok_or_else(overflow)?;
    if total_cells > 1_000_000 {
        return Err(format!(
            "composed text has {total_cells} ink cells, over the 1000000-cell cap"
        ));
    }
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
        // Saturating: after the last glyph the advance is
        // unused, and a huge spacing must not overflow there.
        x_px = x_px.saturating_add(widths[idx]).saturating_add(spacing);
    }
    Ok((cells, composed_w, composed_h))
}

/// Ideal drawing of `text` centred in a width x height grid, with
/// inclusive bbox of the composed glyph block. Err if it does not
/// fit -- never clips. Err, never a panic, on a corrupt
/// colour/symbol/dot token (2026-12-20 direct-corrupt residual):
/// this returns `Result`, so feeding the tokens verbatim to
/// `Block::new` turned a hand-corrupted caller configuration
/// into a panic inside a checked API. Tokens are validated up
/// front, whether or not the text actually has ink of that kind
/// (a space text with a corrupt symbol, or a no-dot text with a
/// corrupt dot symbol, previously returned a silently empty or
/// dotless drawing); empty text is already rejected by
/// `compose_text`, and the zero-size guard below keeps the
/// inclusive-bbox subtraction (`ox + cw - 1`) from ever
/// underflowing if composition ever yields a zero dimension.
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
    render_text_drawing_at(
        text, width, height, scale, symbol, dot_symbol, color, spacing, None,
    )
}

/// `render_text_drawing` with an explicit composition-block
/// origin (`None` = centred, the public behaviour). The origin
/// must keep the whole block inside the grid; an origin that
/// does not fit is an Err, never a clip or a panic.
#[allow(clippy::too_many_arguments)]
fn render_text_drawing_at(
    text: &str,
    width: usize,
    height: usize,
    scale: usize,
    symbol: &str,
    dot_symbol: Option<&str>,
    color: &str,
    spacing: usize,
    origin: Option<(usize, usize)>,
) -> Result<RenderedText, String> {
    if !is_valid_token(color) {
        return Err(format!("invalid colour token {}", py_repr_str(color)));
    }
    if !is_valid_token(symbol) {
        return Err(format!("invalid symbol token {}", py_repr_str(symbol)));
    }
    if let Some(dot) = dot_symbol {
        if !is_valid_token(dot) {
            return Err(format!("invalid dot symbol token {}", py_repr_str(dot)));
        }
    }
    let (cells, cw, ch) = compose_text(text, scale, spacing)?;
    if cw == 0 || ch == 0 {
        return Err(format!(
            "text {} composes to a zero-size block ({cw}x{ch})",
            py_repr_str(text)
        ));
    }
    if cw > width || ch > height {
        return Err(format!(
            "text {} at scale {scale} needs {cw}x{ch}, grid is {width}x{height}",
            py_repr_str(text)
        ));
    }
    let (ox, oy) = match origin {
        None => ((width - cw) / 2, (height - ch) / 2),
        Some((ox, oy)) => {
            if ox > width - cw || oy > height - ch {
                return Err(format!(
                    "text {} at scale {scale} needs {cw}x{ch} at origin ({ox}, {oy}), grid is {width}x{height}",
                    py_repr_str(text)
                ));
            }
            (ox, oy)
        }
    };
    let blocks: Vec<Block> = cells
        .into_iter()
        .map(|((x, y), ink)| {
            let sym = if ink == '#' {
                symbol
            } else {
                dot_symbol.unwrap_or(symbol)
            };
            Block::try_new(ox + x, oy + y, color, sym)
        })
        .collect::<Result<Vec<Block>, String>>()?;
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

/// Valid sentinel token distinct from every reserved token.
fn sentinel_token<'a>(base: &str, reserved: impl Iterator<Item = &'a str>) -> String {
    let reserved: Vec<&str> = reserved.collect();
    let mut sentinel = base.to_string();
    while reserved.contains(&sentinel.as_str()) {
        sentinel.push('x');
    }
    sentinel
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
    /// Configured dot symbol. It may be set even when the answer
    /// has no dot ink; the prompt promises it only when dot ink
    /// actually exists (2026-12-20 prompt fix).
    pub dot_symbol: Option<String>,
    /// Colour name.
    pub color: String,
    /// Glyph scale factor.
    pub scale: usize,
    /// Inclusive composition block (x0, y0, x1, y1): the rectangle
    /// occupied by the glyph cells, including empty edge rows or
    /// columns inside glyph cells. Not necessarily the ink
    /// bounding box.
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
    /// Internal dot token to actually use. Normally the
    /// configured `internal_dot`, unchanged. The fields are
    /// public, so a hand-built task can carry a plain
    /// `dot_symbol` with `internal_dot` missing or invalid;
    /// using it verbatim panicked in `Block::new` ("" is not a
    /// valid token), in verification and again in decode via
    /// `candidate_ideal` (2026-12-20 panic residual). In that
    /// broken configuration, reconstruct the token generation
    /// would have stored for the plain symbol (aliases
    /// included); `None` when that is impossible or would
    /// collide with the body token, meaning dot ink merges
    /// into the body token as in a no-dot-symbol task. This
    /// never makes the dot symbol promised: acceptance still
    /// requires the configured internal token (see
    /// `verify_semantic_answer`), so a broken configuration
    /// costs form issues and the verdict, never a pass.
    fn effective_internal_dot(&self) -> Option<String> {
        match &self.internal_dot {
            Some(token) if is_valid_token(token) => Some(token.clone()),
            _ => self
                .dot_symbol
                .as_deref()
                .and_then(|plain| internal_token(plain).ok())
                .filter(|token| token != &self.effective_internal_symbol()),
        }
    }

    /// Internal body token to actually use. Normally the
    /// configured `internal_symbol`, unchanged. The fields are
    /// public, so a hand-built task can carry a corrupt internal
    /// body token (`""`, `" "`, `"a b"`, a delimiter); using it
    /// verbatim panicked in `Block::new` when
    /// `verify_semantic_answer` was called directly, even though
    /// the complexity paths shield it by delegating on a repaired
    /// clone (2026-12-20 direct-corrupt residual). In that broken
    /// configuration, reconstruct the token generation would
    /// have stored for the plain symbol (aliases included); when
    /// that is impossible (plain symbol not representable), a
    /// sentinel distinct from every ideal symbol and from the
    /// configured dot token, so each body cell is exactly one
    /// content mismatch. Same reconstruction as
    /// `effective_internal_body` in engine-complexity, so direct
    /// and shielded scoring account identically. This never
    /// makes a corrupt configuration pass: verification charges
    /// a form issue per body cell (see `verify_semantic_answer`).
    fn effective_internal_symbol(&self) -> String {
        if is_valid_token(&self.internal_symbol) {
            return self.internal_symbol.clone();
        }
        internal_token(&self.symbol).unwrap_or_else(|_| {
            sentinel_token(
                "corrupt-body-symbol",
                self.ideal()
                    .filled_cells()
                    .iter()
                    .map(|b| b.symbol.as_str())
                    .chain(self.internal_dot.iter().map(|s| s.as_str())),
            )
        })
    }

    /// Colour token to actually use. Normally the configured
    /// `color`, unchanged. A hand-corrupted colour panicked in
    /// `Block::new` on every filled answer cell, unknown-symbol
    /// cells included, when verification was called directly
    /// (2026-12-20 direct-corrupt residual). In that broken
    /// configuration, fall back to the ideal's own colour, so
    /// content accounting still compares cell for cell; when no
    /// ideal cell carries a valid colour either, a sentinel
    /// distinct from every ideal colour. Same fallback as
    /// `effective_color` in engine-complexity. Verification
    /// charges a form issue per filled cell, so the broken
    /// configuration costs the verdict, never a pass.
    fn effective_color(&self) -> String {
        if is_valid_token(&self.color) {
            return self.color.clone();
        }
        match self
            .ideal()
            .filled_cells()
            .iter()
            .find(|b| is_valid_token(&b.color))
        {
            Some(b) => b.color.clone(),
            None => sentinel_token(
                "corrupt-colour",
                self.ideal().filled_cells().iter().map(|b| b.color.as_str()),
            ),
        }
    }

    /// Ideal drawing for a candidate answer. Effective tokens,
    /// as for the dot: a corrupt internal body token or colour
    /// renders the reconstructed candidate instead of panicking
    /// (directly, or again inside decode during verification);
    /// the form-issue accounting lives in
    /// `verify_semantic_answer`, not here.
    pub fn candidate_ideal(&self, text: &str) -> Result<Drawing, String> {
        let internal_dot = self.effective_internal_dot();
        // Anchor candidates at this task's own composition-block
        // origin (2026-12-20 duplication fix: a nonzero seed now
        // places the block off-centre), clamped so a wider/taller
        // candidate that would fit centred still fits. For the
        // answer text itself this reproduces the ideal exactly,
        // so decode distance 0 still means the ideal drawing.
        // A hand-corrupted bbox is clamped the same way, never
        // fed verbatim to the renderer.
        let origin = match compose_text(text, self.scale, 1) {
            Ok((_, cw, ch)) if cw <= self.task.width && ch <= self.task.height => Some((
                self.bbox.0.min(self.task.width - cw),
                self.bbox.1.min(self.task.height - ch),
            )),
            _ => None,
        };
        let (drawing, _) = render_text_drawing_at(
            text,
            self.task.width,
            self.task.height,
            self.scale,
            &self.effective_internal_symbol(),
            internal_dot.as_deref(),
            &self.effective_color(),
            1,
            origin,
        )?;
        Ok(drawing)
    }

    /// Score a plain-grid answer. Classification separates
    /// semantic from drawing quality (correct-perfect /
    /// correct-imperfect / wrong-perfect / wrong-imperfect /
    /// undecodable).
    pub fn verify_semantic_answer(&self, answer: &str) -> SemanticResult {
        let (width, height) = (self.task.width, self.task.height);
        // Hand-built zero task dimensions (2026-12-20 residual):
        // building the answer drawing panicked inside
        // Drawing::from_cells. A zero grid can hold no correct
        // answer, so score verdict 0 with an explicit issue.
        if width == 0 || height == 0 {
            let issue = format!("task grid is {width}x{height}; no answer can be correct");
            return SemanticResult {
                write: WriteResult {
                    result: 0.0,
                    all_satisfied: false,
                    test_a: None,
                    test_b: None,
                    rule_results: Vec::new(),
                    form_issues: vec![issue.clone()],
                    n_filled: 0,
                    reference_size: self.ideal().n_filled(),
                    verdict: 0.0,
                    rules_satisfied: 0,
                    rules_total: self.task.rules.len(),
                    contentful_rules_satisfied: 0,
                    cells_matching: 0,
                    cells_total: 0,
                    content_score: 0.0,
                    content_cells_matching: 0,
                    content_cells_total: self.ideal().n_filled(),
                    form_score: 0.0,
                    form_issue_count: 1,
                },
                classification: "undecodable".to_string(),
                decoded_text: None,
                decode_distance: None,
                semantic_correct: false,
                form_issues: vec![issue],
            };
        }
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
        // The prompt promises a distinct dot symbol only when the
        // answer really has dot ink (2026-12-20 prompt fix); the
        // configured `dot_symbol` may still be set on a no-dot task.
        // Acceptance must match prompt + ideal exactly: a dot symbol
        // is allowed only when it is distinct from the body symbol,
        // the answer has dot ink, AND the ideal actually contains
        // dot-token cells. Otherwise each dot-symbol cell is a form
        // issue, exactly like any other unpromised symbol -- but the
        // cell is still kept in the drawing so the content error
        // against the ideal is counted cell for cell, as it was
        // before this fix: substituted for body ink or added on
        // background, it mismatches the ideal either way. A wholly
        // unknown symbol is kept the same way (2026-12-20 residual
        // audit): the prompt allows only the stated symbol(s) and
        // '.', so an unknown-symbol cell differs from the ideal
        // whatever the ideal holds there, and dropping it hid the
        // content error of extra ink on background (verdict was
        // already 0 via the form issue, but content error read 0
        // and decode distance ignored the ink entirely). It is
        // kept under a sentinel token distinct from both internal
        // tokens -- the actual character may not be a valid engine
        // token at all (space, delimiters) -- in the task colour,
        // so each such cell is exactly one content mismatch plus
        // one form issue, the same accounting as an unpromised dot
        // symbol, never two content mismatches for one cell. When
        // dot ink is merged
        // into the body symbol (no distinct dot symbol configured,
        // or dot symbol == body symbol) the prompt declares that
        // equivalence and those cells arrive as body cells, so no
        // special case is needed here.
        // Corrupt internal body/colour tokens (public fields,
        // hand-built task): never fed verbatim to `Block::new`
        // (that panicked on direct calls; the complexity paths
        // shield it with a repaired clone). Effective tokens
        // keep content accounting cell-for-cell, and every
        // affected cell takes an explicit form issue below --
        // one per body cell for the body token, one per filled
        // cell for the colour, the same accounting and wording
        // as the complexity shield -- so the verdict can never
        // pass through a corrupt token. A corrupt token no
        // answer cell uses takes no issue, as with a corrupt
        // dot token on a no-dot answer.
        let body_corrupt = !is_valid_token(&self.internal_symbol);
        let colour_corrupt = !is_valid_token(&self.color);
        let effective_symbol = self.effective_internal_symbol();
        let effective_color = self.effective_color();
        let dot_promised = match (&self.dot_symbol, &self.internal_dot) {
            (Some(plain), Some(token)) => {
                plain != &self.symbol
                    && token != &effective_symbol
                    && answer_has_dot_ink(&self.answer_text)
                    && self
                        .ideal()
                        .filled_cells()
                        .iter()
                        .any(|b| &b.symbol == token)
            }
            _ => false,
        };
        // Sentinel for unknown-symbol cells (see above): a valid
        // token guaranteed distinct from both internal tokens, so
        // no ideal cell can ever match it. Distinct unknown
        // characters collapse to it; that loses nothing, since
        // content is scored cell-by-cell against the ideal and
        // every such cell mismatches regardless of which unknown
        // character it was (the character itself is preserved in
        // the form issue).
        let unknown_token = sentinel_token(
            "unknown-symbol",
            std::iter::once(effective_symbol.as_str())
                .chain(self.internal_dot.iter().map(|s| s.as_str()))
                .chain(
                    self.ideal()
                        .filled_cells()
                        .iter()
                        .map(|b| b.symbol.as_str()),
                ),
        );
        // Token a dot-symbol cell is kept under: the effective
        // internal dot token (see `effective_internal_dot`; the
        // old `unwrap_or_default()` fed "" to `Block::new` and
        // panicked when `internal_dot` was missing, reachable
        // through `verify_semantic_with_checksum`, which
        // delegates here first). Such a cell is already
        // unpromised (`dot_promised` is false), so it takes a
        // form issue and verdict 0 either way; it must still be
        // kept, cleanly, for content accounting. When no
        // effective token exists (plain symbol not representable,
        // or reconstruction would collide with the body token),
        // fall back to a sentinel distinct from the body token
        // and from every ideal symbol, so the cell is exactly
        // one content mismatch.
        let dot_token = self.effective_internal_dot().unwrap_or_else(|| {
            sentinel_token(
                "missing-dot-symbol",
                std::iter::once(effective_symbol.as_str()).chain(
                    self.ideal()
                        .filled_cells()
                        .iter()
                        .map(|b| b.symbol.as_str()),
                ),
            )
        });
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
                let is_body = ch_s == self.symbol;
                let is_dot = !is_body && self.dot_symbol.as_deref() == Some(ch_s.as_str());
                if colour_corrupt {
                    issues.push(format!(
                        "line {y} cell {x}: invalid colour token {}",
                        py_repr_str(&self.color)
                    ));
                }
                if body_corrupt && is_body {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} not allowed \
                         (invalid internal symbol token)",
                        py_repr_str(&self.symbol)
                    ));
                }
                if !is_body && !is_dot {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} not allowed",
                        py_repr_str(&ch_s)
                    ));
                    // Kept, not dropped: extra ink on background
                    // must count as a content mismatch exactly as
                    // allowed-symbol extra ink does; substitution
                    // for ideal ink was already one mismatch and
                    // stays exactly one.
                    blocks.push(Block::new(
                        x,
                        y,
                        effective_color.clone(),
                        unknown_token.clone(),
                    ));
                    continue;
                }
                if is_dot && !dot_promised {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} not allowed",
                        py_repr_str(&ch_s)
                    ));
                }
                let token = if is_body {
                    effective_symbol.clone()
                } else {
                    dot_token.clone()
                };
                blocks.push(Block::new(x, y, effective_color.clone(), token));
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
        // Safe access: hand-built ragged drawings must not panic.
        let cell = |d: &Drawing, x: usize, y: usize| {
            d.cells.get(y).and_then(|row| row.get(x)).cloned().flatten()
        };
        let mut n = 0;
        for y in 0..a.height.max(b.height) {
            for x in 0..a.width.max(b.width) {
                if cell(a, x, y) != cell(b, x, y) {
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
    // Effective tokens, so a hand-broken missing/invalid
    // `internal_dot` or corrupt `internal_symbol` still renders
    // dot/body cells as the plain symbols instead of leaking the
    // raw internal token (e.g. "comma") into a
    // one-character-per-cell row.
    let internal_dot = sem.effective_internal_dot();
    let internal_symbol = sem.effective_internal_symbol();
    sem.ideal()
        .cells
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| match cell {
                    None => ".".to_string(),
                    Some(b) => {
                        if b.symbol == internal_symbol {
                            sem.symbol.clone()
                        } else if internal_dot.as_deref() == Some(b.symbol.as_str())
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
    /// Seed for the deterministic generator (same seed, same
    /// task). Seed 0 is the canonical centred task; a nonzero
    /// seed also selects the composition-block placement inside
    /// the grid (see `placement_origin`), so identical content
    /// drawn under different seeds is usually a different task.
    /// The seed never appears in the prompt.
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

/// Spell a non-negative integer in English words. Prompt
/// conventions (scale, spacing, glyph-cell size) are spelled out
/// rather than written as digits on purpose: a new standalone
/// digit in the prompt could coincide with an arithmetic answer
/// and trip `leak_check`, which would reject (and in a battery,
/// reseed) tasks that were previously accepted -- changing task
/// selection, which a prompt-only fix must not do.
fn spell_number(n: usize) -> String {
    const ONES: [&str; 20] = [
        "zero",
        "one",
        "two",
        "three",
        "four",
        "five",
        "six",
        "seven",
        "eight",
        "nine",
        "ten",
        "eleven",
        "twelve",
        "thirteen",
        "fourteen",
        "fifteen",
        "sixteen",
        "seventeen",
        "eighteen",
        "nineteen",
    ];
    const TENS: [&str; 10] = [
        "", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety",
    ];
    fn under_thousand(n: usize, ones: &[&str; 20], tens: &[&str; 10]) -> String {
        let mut parts: Vec<String> = Vec::new();
        if n >= 100 {
            parts.push(format!("{} hundred", ones[n / 100]));
        }
        let rest = n % 100;
        if rest >= 20 {
            if rest.is_multiple_of(10) {
                parts.push(tens[rest / 10].to_string());
            } else {
                parts.push(format!("{}-{}", tens[rest / 10], ones[rest % 10]));
            }
        } else if rest > 0 {
            parts.push(ones[rest].to_string());
        }
        parts.join(" ")
    }
    if n < 20 {
        return ONES[n].to_string();
    }
    let mut parts: Vec<String> = Vec::new();
    let mut rest = n;
    for (value, name) in [
        (1_000_000_000usize, "billion"),
        (1_000_000, "million"),
        (1_000, "thousand"),
    ] {
        if rest >= value {
            parts.push(format!(
                "{} {name}",
                under_thousand(rest / value, &ONES, &TENS)
            ));
            rest %= value;
        }
    }
    if rest > 0 {
        parts.push(under_thousand(rest, &ONES, &TENS));
    }
    parts.join(" ")
}

/// Whether the composed answer actually contains dot ink ('o'
/// cells in the canonical glyphs). The prompt may promise a dot
/// symbol only when this is true (semantic audit 2026-12-20:
/// 380 of 476 sampled glyph tasks promised one with no dot ink).
fn answer_has_dot_ink(answer_text: &str) -> bool {
    answer_text.chars().any(|ch| {
        glyph_rows(&ch.to_string())
            .map(|rows| rows.iter().any(|row| row.contains('o')))
            .unwrap_or(false)
    })
}

/// Composition-block origin for a generated task.
///
/// Seed 0 is the canonical centred task (the historical default;
/// golden ideals and default-option callers are unchanged). A
/// nonzero seed deterministically selects one of every origin
/// that keeps the block inside the grid, hashed from the seed
/// and the task parameters (SplitMix64 finalizer, multiply-high
/// index). Before this (2026-12-20 K4(iii) fresh-seed sample,
/// seed_start 900241) the seed never entered the prompt or the
/// ideal at all: two battery seeds drawing the same glyph
/// (900279 and 900435, both 'ن' at 17x17 with '+') produced a
/// byte-identical prompt and ideal, because the glyph branch
/// has only 48 contents and the word branch 50-66 per size
/// band, so same-content draws are ordinary birthday collisions
/// (expected ~0.38 exact-duplicate pairs per 240-task sample).
/// Placement multiplies each content by its number of origins
/// (e.g. 'ن' at 17x17: 11 x 9 = 99), which materially expands
/// the distinct-task space; it cannot make duplication
/// impossible -- the space stays finite, so two seeds can still
/// draw the same content at the same origin. Preventing that
/// outright needs battery-level distinctness enforcement, which
/// lives outside this module.
///
/// Arithmetic guard: origins whose block coordinates would
/// state the answer as a standalone number in the prompt are
/// excluded, so placement never turns a previously accepted
/// arithmetic task into a leak rejection. (Origins that avoid
/// a leak the centred placement had are allowed, so a few
/// previously rejected questions become issuable.) If every
/// origin leaks, fall back to centred and let `leak_check`
/// decide exactly as before. The prompt states the chosen
/// block coordinates literally, so prompt, ideal and private
/// uniqueness rules stay in correspondence; the seed itself
/// never appears in the prompt.
#[allow(clippy::too_many_arguments)]
fn placement_origin(
    kind: &str,
    answer_text: &str,
    width: usize,
    height: usize,
    scale: usize,
    symbol: &str,
    dot_symbol: Option<&str>,
    color: &str,
    seed: u64,
) -> Option<(usize, usize)> {
    if seed == 0 {
        return None;
    }
    let (_, cw, ch) = compose_text(answer_text, scale, 1).ok()?;
    if cw > width || ch > height {
        return None; // renderer reports the fit error as before
    }
    let answer_value: Option<usize> = if kind == "arithmetic" {
        answer_text.parse().ok()
    } else {
        None
    };
    let mut origins: Vec<(usize, usize)> = Vec::new();
    for oy in 0..=(height - ch) {
        for ox in 0..=(width - cw) {
            if let Some(v) = answer_value {
                if ox == v || oy == v || ox + cw - 1 == v || oy + ch - 1 == v {
                    continue;
                }
            }
            origins.push((ox, oy));
        }
    }
    if origins.is_empty() {
        return None;
    }
    // SplitMix64-style mixing of seed + parameters, so the same
    // seed under different content/size/symbol places
    // independently, and neighbouring seeds decorrelate.
    let mut z = seed ^ 0x7365_6d61_6e74_6963; // "semantic"
    let mut mix = |bytes: &[u8]| {
        for &b in bytes {
            z = (z ^ u64::from(b)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            z ^= z >> 29;
        }
    };
    mix(kind.as_bytes());
    mix(answer_text.as_bytes());
    mix(symbol.as_bytes());
    mix(dot_symbol.unwrap_or("").as_bytes());
    mix(color.as_bytes());
    for n in [width, height, scale] {
        mix(&(n as u64).to_le_bytes());
    }
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^= z >> 31;
    let idx = ((z as u128 * origins.len() as u128) >> 64) as usize;
    Some(origins[idx])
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
    let origin = placement_origin(
        kind,
        &answer_text,
        width,
        height,
        scale,
        symbol,
        dot_symbol,
        color,
        seed,
    );
    let (ideal, bbox) = render_text_drawing_at(
        &answer_text,
        width,
        height,
        scale,
        &internal_symbol,
        internal_dot.as_deref(),
        color,
        1,
        origin,
    )?;
    // An answer with no ink at all -- the space glyph, or a word
    // of spaces only -- composes to an empty ideal. That is not
    // a task: there is nothing to draw, and `Task::new` panics
    // on an empty ideal ("a task's ideal drawing must not be
    // empty"; the 6/540 space-glyph panics in the 2026-12-20
    // complexity audit). Reject cleanly here, at construction,
    // before certification or prompt building. Composition
    // itself stays permissive (`compose_text`/`render_text_drawing`
    // of a space are legitimately empty -- a space inside a word
    // is spacing, not ink), and every previously valid task has
    // ink, so no valid ideal, seed, or prompt changes.
    if ideal.n_filled() == 0 {
        return Err(format!(
            "answer {} draws no ink: a semantic task needs a non-empty ideal drawing",
            py_repr_str(&answer_text)
        ));
    }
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
    // Prompt-only fairness fix (semantic audit 2026-12-20): every
    // statement below must be literally true of the ideal, and the
    // composition conventions must be stated. The ideal, symbols,
    // seed and task selection are untouched -- in particular
    // `dot_symbol`/`internal_dot` still hold whatever was
    // configured; only what the prompt promises changes.
    //
    // A dot symbol is promised only when the answer really has
    // dot ink and a distinct dot symbol is configured. When dot
    // ink exists but no distinct dot symbol is configured (word
    // tasks), the merged-dot rule is stated instead of left
    // implicit. When there is no dot ink, the prompt says so and
    // names no dot symbol at all.
    let has_dot_ink = answer_has_dot_ink(&answer_text);
    let distinct_dot: Option<&str> = match dot_symbol {
        Some(d) if has_dot_ink && d != symbol => Some(d),
        _ => None,
    };
    let sym_text = match distinct_dot {
        Some(d) => format!(
            "only the symbol {} for the body and {} for dots",
            py_repr_str(symbol),
            py_repr_str(d)
        ),
        None => format!("only the symbol {}", py_repr_str(symbol)),
    };
    let dot_sentence = if distinct_dot.is_some() {
        None
    } else if has_dot_ink {
        Some(format!(
            "The glyphs' dot cells are drawn with the same symbol {} as the body and are not distinguished from body cells.",
            py_repr_str(symbol)
        ))
    } else {
        Some("There are no dot cells in this drawing.".to_string())
    };
    // Composition conventions. Numbers are spelled out (see
    // `spell_number`) so no new standalone digit can collide with
    // an arithmetic answer in `leak_check`.
    let has_arabic = is_arabic(&answer_text);
    let has_non_arabic = answer_text
        .chars()
        .any(|ch| !ARABIC_GLYPH_TABLE.iter().any(|(c, _)| c.starts_with(ch)));
    let cell_sizes = match (has_arabic, has_non_arabic) {
        (true, true) => "Arabic glyph cells are seven base pixels wide by nine tall and other glyph cells are five base pixels wide by seven tall",
        (true, false) => "each glyph cell is seven base pixels wide by nine tall",
        _ => "each glyph cell is five base pixels wide by seven tall",
    };
    let direction = if has_arabic {
        "Arabic letters are drawn in their isolated forms, characters are laid out right to left (the first character is rightmost), and glyphs are not mirrored"
    } else {
        "characters are laid out left to right (the first character is leftmost)"
    };
    let scale_word = spell_number(scale);
    // The exact pixel shapes are a fixed-font convention, not
    // determined by the prompt; the wording says "conventional"
    // and "fixed pixel font" without claiming the prompt pins the
    // bitmap (embedding the font table would change what this
    // branch measures). See
    // rust/research/semantic-prompt-fix-20261220.md.
    let conventions = format!(
        "Glyph conventions: each character is drawn in the conventional block-letter form of a fixed pixel font; {cell_sizes}; the scale factor is {scale_word}, so each base pixel becomes a {scale_word} by {scale_word} block of cells; adjacent glyph cells, when there is more than one character, are separated by exactly one blank base-pixel column (scaled with the glyphs), and glyph cells are bottom-aligned within the composition block; {direction}."
    );
    let mut sentences = vec![
        question.clone(),
        format!(
            "Draw your answer on a {width} by {height} grid, x from 0 to {} left to right, y from 0 to {} top to bottom, using {sym_text}.",
            width - 1,
            height - 1
        ),
    ];
    if let Some(s) = dot_sentence {
        sentences.push(s);
    }
    sentences.push(format!(
        "The composition block (the rectangle occupied by the glyph cells, including any empty rows or columns at the edges of glyph cells) is exactly x {x0} to {x1}, y {y0} to {y1}; ink need not touch all four sides of this block, and every cell outside it is empty."
    ));
    sentences.push(conventions);
    if public_count {
        sentences.push(format!("Exactly {} cells are filled.", ideal.n_filled()));
    }
    if !extra_prompt.is_empty() {
        sentences.push(extra_prompt.to_string());
    }
    sentences.push(if let Some(d) = distinct_dot {
        format!(
            "Answer with exactly {height} lines of exactly {width} characters each: {} where a body cell is filled, {} where a dot cell is filled, '.' where a cell is empty. No other text.",
            py_repr_str(symbol),
            py_repr_str(d)
        )
    } else {
        format!(
            "Answer with exactly {height} lines of exactly {width} characters each: {} where a cell is filled, '.' where it is empty. No other text.",
            py_repr_str(symbol)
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

    fn fast_opts() -> SemanticOptions {
        SemanticOptions {
            scale: Some(1),
            certify: false,
            ..Default::default()
        }
    }

    #[test]
    fn dot_symbol_promised_only_when_dot_ink_exists_all_glyphs() {
        // Semantic audit 2026-12-20: 380/476 sampled glyph tasks
        // promised a dot symbol with no dot ink. Exhaustive over
        // the 48-letter glyph pool: promise iff dot ink exists,
        // and the ideal uses the dot symbol iff dot ink exists.
        let pool: Vec<String> = arabic_glyphs()
            .iter()
            .map(|s| s.to_string())
            .chain(('A'..='Z').map(|c| c.to_string()))
            .collect();
        assert_eq!(pool.len(), 48);
        let mut dotted = 0usize;
        for ch in &pool {
            let sem = generate_glyph_task(ch, &fast_opts()).unwrap();
            let has_dot_ink = glyph_rows(ch).unwrap().iter().any(|row| row.contains('o'));
            if has_dot_ink {
                dotted += 1;
            }
            assert_eq!(
                sem.prompt().contains("for dots"),
                has_dot_ink,
                "{ch}: dot promise vs dot ink: {}",
                sem.prompt()
            );
            assert_eq!(
                sem.prompt().contains("where a dot cell is filled"),
                has_dot_ink,
                "{ch}: answer-format dot clause: {}",
                sem.prompt()
            );
            if !has_dot_ink {
                assert!(
                    sem.prompt()
                        .contains("There are no dot cells in this drawing."),
                    "{ch}: {}",
                    sem.prompt()
                );
            }
            // Body '=', dot '-' by default; ideal unchanged.
            let rows = plain_rows(&sem).join("\n");
            assert_eq!(rows.contains('-'), has_dot_ink, "{ch}: ideal dot ink");
            assert!(rows.contains('='), "{ch}: ideal body ink");
            // Composition-block wording with this task's own bbox,
            // never the old ink-bounding-box claim.
            let (x0, y0, x1, y1) = sem.bbox;
            assert!(
                sem.prompt().contains(&format!(
                    "The composition block (the rectangle occupied by the glyph cells, \
                     including any empty rows or columns at the edges of glyph cells) \
                     is exactly x {x0} to {x1}, y {y0} to {y1}; ink need not touch \
                     all four sides of this block, and every cell outside it is empty."
                )),
                "{ch}: {}",
                sem.prompt()
            );
            assert!(
                !sem.prompt().contains("bounding box is exactly"),
                "{ch}: {}",
                sem.prompt()
            );
        }
        assert_eq!(dotted, 9, "dotted letters in the 48-letter pool");
    }

    #[test]
    fn arabic_word_direction_isolated_and_merged_dots_stated() {
        // Dotted Arabic word, word-task default has no dot symbol:
        // merged-dot rule, RTL and isolated forms must be stated.
        let sem = generate_word_task("بيت", &SemanticOptions::default()).unwrap();
        assert!(sem.prompt().contains("right to left"), "{}", sem.prompt());
        assert!(
            sem.prompt().contains("the first character is rightmost"),
            "{}",
            sem.prompt()
        );
        assert!(sem.prompt().contains("isolated forms"), "{}", sem.prompt());
        assert!(sem.prompt().contains("not mirrored"), "{}", sem.prompt());
        assert!(
            sem.prompt().contains(
                "The glyphs' dot cells are drawn with the same symbol '#' as the body \
                 and are not distinguished from body cells."
            ),
            "{}",
            sem.prompt()
        );
        assert!(!sem.prompt().contains("for dots"), "{}", sem.prompt());
        // Undotted Arabic word: direction stated, no dot promise,
        // no merged-dot claim.
        let sem = generate_word_task("حل", &SemanticOptions::default()).unwrap();
        assert!(sem.prompt().contains("right to left"), "{}", sem.prompt());
        assert!(sem.prompt().contains("isolated forms"), "{}", sem.prompt());
        assert!(
            sem.prompt()
                .contains("There are no dot cells in this drawing."),
            "{}",
            sem.prompt()
        );
        assert!(
            !sem.prompt().contains("not distinguished"),
            "{}",
            sem.prompt()
        );
        // Latin word: LTR stated, no Arabic direction claim.
        let sem = generate_word_task("AB", &SemanticOptions::default()).unwrap();
        assert!(
            sem.prompt().contains(
                "characters are laid out left to right (the first character is leftmost)"
            ),
            "{}",
            sem.prompt()
        );
        assert!(!sem.prompt().contains("right to left"), "{}", sem.prompt());
        // Explicit distinct dot symbol on a dotted word is promised.
        let opts = SemanticOptions {
            dot_symbol: Some(Some("-".to_string())),
            certify: false,
            ..Default::default()
        };
        let sem = generate_word_task("بيت", &opts).unwrap();
        assert!(
            sem.prompt()
                .contains("only the symbol '#' for the body and '-' for dots"),
            "{}",
            sem.prompt()
        );
        // Dot symbol equal to body symbol: merged rule, no promise
        // of a distinct dot symbol.
        let opts = SemanticOptions {
            symbol: Some("-".to_string()),
            certify: false,
            ..Default::default()
        };
        let sem = generate_glyph_task("ي", &opts).unwrap();
        assert!(!sem.prompt().contains("for dots"), "{}", sem.prompt());
        assert!(
            sem.prompt().contains("not distinguished from body cells"),
            "{}",
            sem.prompt()
        );
    }

    #[test]
    fn composition_conventions_stated() {
        let sem = generate_arithmetic_task(47, 58, "+", &SemanticOptions::default()).unwrap();
        for clause in [
            "conventional block-letter form of a fixed pixel font",
            "each glyph cell is five base pixels wide by seven tall",
            "the scale factor is two, so each base pixel becomes a two by two block of cells",
            "separated by exactly one blank base-pixel column (scaled with the glyphs)",
            "glyph cells are bottom-aligned within the composition block",
            "characters are laid out left to right",
            "There are no dot cells in this drawing.",
        ] {
            assert!(
                sem.prompt().contains(clause),
                "missing {clause:?}: {}",
                sem.prompt()
            );
        }
        let sem = generate_glyph_task("ي", &SemanticOptions::default()).unwrap();
        for clause in [
            "each glyph cell is seven base pixels wide by nine tall",
            "the scale factor is three, so each base pixel becomes a three by three block of cells",
            "one blank base-pixel column",
            "bottom-aligned",
            "isolated forms",
            "right to left",
        ] {
            assert!(
                sem.prompt().contains(clause),
                "missing {clause:?}: {}",
                sem.prompt()
            );
        }
    }

    #[test]
    fn spelled_convention_numbers_cannot_leak_arithmetic_answer() {
        assert_eq!(spell_number(1), "one");
        assert_eq!(spell_number(2), "two");
        assert_eq!(spell_number(3), "three");
        assert_eq!(spell_number(5), "five");
        assert_eq!(spell_number(7), "seven");
        assert_eq!(spell_number(9), "nine");
        assert_eq!(spell_number(21), "twenty-one");
        assert_eq!(spell_number(105), "one hundred five");
        // Answer equals the scale factor; spelled-out conventions
        // add no standalone digit, so the task is not leak-rejected
        // (which would change battery task selection).
        let opts = SemanticOptions {
            scale: Some(1),
            width: Some(30),
            height: Some(30),
            certify: false,
            ..Default::default()
        };
        let sem = generate_arithmetic_task(11, 10, "-", &opts).unwrap();
        assert_eq!(sem.answer_text, "1");
        assert!(
            sem.prompt().contains("the scale factor is one"),
            "{}",
            sem.prompt()
        );
        assert!(leak_check(&sem).is_empty(), "{}", sem.prompt());
    }

    #[test]
    fn ideal_unchanged_golden_glyph() {
        // Prompt-only fix: pin one ideal byte for byte.
        let sem = generate_glyph_task("K", &fast_opts()).unwrap();
        let expected = [
            ".........",
            ".........",
            "..=...=..",
            "..=..=...",
            "..=.=....",
            "..==.....",
            "..=.=....",
            "..=..=...",
            "..=...=..",
            ".........",
            ".........",
        ];
        assert_eq!(plain_rows(&sem), expected);
        assert_eq!(sem.bbox, (2, 2, 6, 8));
        assert_eq!(sem.symbol, "=");
        assert_eq!(sem.dot_symbol.as_deref(), Some("-"));
    }

    fn replace_first(text: &str, from: char, to: char) -> String {
        let mut done = false;
        text.chars()
            .map(|c| {
                if c == from && !done {
                    done = true;
                    to
                } else {
                    c
                }
            })
            .collect()
    }

    fn mismatches(result: &SemanticResult) -> usize {
        result.write.content_cells_total - result.write.content_cells_matching
    }

    #[test]
    fn no_dot_task_dot_symbol_is_form_and_content_error() {
        // Adversarial (2026-12-20 verify fix): 'K' has no dot ink,
        // so the prompt promises only '=' and says there are no dot
        // cells, yet '-' stays configured as dot_symbol. Before the
        // fix a '-' cell was accepted as an allowed symbol (no form
        // issue, form_score 1.0); it already lost the verdict and
        // counted as a content mismatch via the private rules, but
        // acceptance contradicted the prompt. Now it must be both.
        let sem = generate_glyph_task("K", &fast_opts()).unwrap();
        assert_eq!(sem.dot_symbol.as_deref(), Some("-"));
        assert!(sem.prompt().contains("There are no dot cells"));
        let ideal = plain_rows(&sem).join("\n");

        // Exact ideal still passes cleanly.
        let result = sem.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert_eq!(result.classification, "correct-perfect");
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);

        // One body cell drawn with the dot symbol.
        let answer = replace_first(&ideal, '=', '-');
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(result.write.result, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), 1, "content error counted");
        assert_eq!(result.form_issues.len(), 1);
        assert!(
            result.form_issues[0].contains("symbol '-' not allowed"),
            "{:?}",
            result.form_issues
        );
        assert!(result.write.form_score < 1.0);

        // Dot symbol as extra ink on background.
        let answer = replace_first(&ideal, '.', '-');
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), 1, "extra ink counted");
        assert_eq!(result.form_issues.len(), 1);
        assert!(result.form_issues[0].contains("symbol '-' not allowed"));

        // Every body cell drawn with the dot symbol.
        let body_cells = ideal.matches('=').count();
        assert!(body_cells > 1);
        let answer = ideal.replace('=', "-");
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), body_cells);
        assert_eq!(result.form_issues.len(), body_cells);

        // Same on a word task with an explicitly configured dot
        // symbol but no dot ink in the answer.
        let opts = SemanticOptions {
            dot_symbol: Some(Some("-".to_string())),
            ..fast_opts()
        };
        let sem = generate_word_task("AB", &opts).unwrap();
        assert!(sem.prompt().contains("There are no dot cells"));
        let ideal = plain_rows(&sem).join("\n");
        let result = sem.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        let answer = replace_first(&ideal, '#', '-');
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 1);
        assert!(result.form_issues[0].contains("symbol '-' not allowed"));

        // Exhaustive over the 48-letter glyph pool: every no-dot
        // glyph (39) rejects one dot-symbol substitution as form +
        // content error; every dotted glyph (9) passes its exact
        // ideal with the dot symbol in use.
        let pool: Vec<String> = arabic_glyphs()
            .iter()
            .map(|s| s.to_string())
            .chain(('A'..='Z').map(|c| c.to_string()))
            .collect();
        let (mut no_dot, mut dotted) = (0usize, 0usize);
        for ch in &pool {
            let sem = generate_glyph_task(ch, &fast_opts()).unwrap();
            let ideal = plain_rows(&sem).join("\n");
            let has_dot_ink = glyph_rows(ch).unwrap().iter().any(|row| row.contains('o'));
            if has_dot_ink {
                dotted += 1;
                let result = sem.verify_semantic_answer(&ideal);
                assert_eq!(result.write.verdict, 1.0, "{ch}");
                assert!(result.form_issues.is_empty(), "{ch}");
            } else {
                no_dot += 1;
                let answer = replace_first(&ideal, '=', '-');
                let result = sem.verify_semantic_answer(&answer);
                assert_eq!(result.write.verdict, 0.0, "{ch}");
                assert_eq!(mismatches(&result), 1, "{ch}");
                assert_eq!(result.form_issues.len(), 1, "{ch}");
            }
        }
        assert_eq!((no_dot, dotted), (39, 9));
    }

    #[test]
    fn genuine_dot_task_passes_and_body_dot_confusion_rejected() {
        // Symmetric case: 'ي' really has dot ink, so '-' is promised
        // and the exact ideal passes; confusing body and dot symbols
        // is a pure content error (both symbols are allowed, so no
        // form issue) and must never verdict-pass.
        let sem = generate_glyph_task("ي", &fast_opts()).unwrap();
        assert!(sem.prompt().contains("for dots"));
        let ideal = plain_rows(&sem).join("\n");
        assert!(ideal.contains('=') && ideal.contains('-'));
        let result = sem.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert_eq!(result.classification, "correct-perfect");
        assert!(result.form_issues.is_empty());
        assert_eq!(mismatches(&result), 0);

        // One dot cell drawn with the body symbol.
        let answer = replace_first(&ideal, '-', '=');
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), 1);
        assert!(result.form_issues.is_empty(), "{:?}", result.form_issues);

        // One body cell drawn with the dot symbol.
        let answer = replace_first(&ideal, '=', '-');
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), 1);
        assert!(result.form_issues.is_empty(), "{:?}", result.form_issues);

        // Dot symbol as extra ink on background: allowed symbol,
        // pure content error, still no verdict.
        let answer = replace_first(&ideal, '.', '-');
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 1);
        assert!(result.form_issues.is_empty(), "{:?}", result.form_issues);

        // Full body/dot swap: every filled cell mismatches.
        let filled = ideal.matches(['=', '-']).count();
        let answer: String = ideal
            .chars()
            .map(|c| match c {
                '=' => '-',
                '-' => '=',
                other => other,
            })
            .collect();
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), filled);

        // Dotted word with an explicit distinct dot symbol: the
        // exact ideal passes with the dot symbol in use.
        let opts = SemanticOptions {
            dot_symbol: Some(Some("-".to_string())),
            ..fast_opts()
        };
        let sem = generate_word_task("بيت", &opts).unwrap();
        assert!(sem.prompt().contains("for dots"));
        let ideal = plain_rows(&sem).join("\n");
        assert!(ideal.contains('#') && ideal.contains('-'));
        let result = sem.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert_eq!(result.classification, "correct-perfect");
        assert!(result.form_issues.is_empty());
    }

    #[test]
    fn merged_dot_equivalence_is_declared_and_passes() {
        // The one declared equivalence: when dot ink is drawn with
        // the body symbol, the prompt says the two are not
        // distinguished, and the exact ideal (dot cells in the body
        // symbol) passes. This is not body/dot confusion -- there is
        // only one symbol to confuse.
        let opts = SemanticOptions {
            symbol: Some("-".to_string()),
            ..fast_opts()
        };
        let sem = generate_glyph_task("ي", &opts).unwrap();
        assert!(sem.prompt().contains("not distinguished from body cells"));
        let ideal = plain_rows(&sem).join("\n");
        assert!(ideal.contains('-') && !ideal.contains('='));
        let result = sem.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert_eq!(result.classification, "correct-perfect");
        assert!(result.form_issues.is_empty());

        // Word-task default: dotted word, dots merged into '#'.
        let sem = generate_word_task("بيت", &fast_opts()).unwrap();
        assert!(sem.prompt().contains("not distinguished from body cells"));
        let ideal = plain_rows(&sem).join("\n");
        assert!(ideal.contains('#') && !ideal.contains('-'));
        let result = sem.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert_eq!(result.classification, "correct-perfect");
        assert!(result.form_issues.is_empty());
    }

    #[test]
    fn empty_cell_marker_and_unrepresentable_symbols_rejected() {
        // Adversarial (2026-12-20 residual audit): '.' is the
        // empty-cell marker in the prompt contract, so it can be
        // neither body nor dot symbol -- the prompt would contradict
        // itself and verify could never see the filled cells.
        // Rejected at construction, unconditionally: even on a
        // no-dot task where the dot symbol is never promised.
        let dot_opts = |dot: &str| SemanticOptions {
            dot_symbol: Some(Some(dot.to_string())),
            ..fast_opts()
        };
        let body_opts = |sym: &str| SemanticOptions {
            symbol: Some(sym.to_string()),
            ..fast_opts()
        };
        for (what, err) in [
            (
                "dotted glyph, dot '.'",
                generate_glyph_task("ي", &dot_opts(".")).unwrap_err(),
            ),
            (
                "no-dot glyph, dot '.'",
                generate_glyph_task("K", &dot_opts(".")).unwrap_err(),
            ),
            (
                "dotted word, dot '.'",
                generate_word_task("بيت", &dot_opts(".")).unwrap_err(),
            ),
            (
                "no-dot word, dot '.'",
                generate_word_task("AB", &dot_opts(".")).unwrap_err(),
            ),
            (
                "glyph, body '.'",
                generate_glyph_task("K", &body_opts(".")).unwrap_err(),
            ),
            (
                "word, body '.'",
                generate_word_task("AB", &body_opts(".")).unwrap_err(),
            ),
            (
                "arithmetic, body '.'",
                generate_arithmetic_task(47, 58, "+", &body_opts(".")).unwrap_err(),
            ),
        ] {
            assert!(err.contains("empty-cell marker"), "{what}: {err}");
        }
        // Same contract, other unrepresentable plain symbols: the
        // answer is exactly one character per cell, so a
        // multi-character symbol can never be drawn (and "eq" would
        // collide with the internal alias of '='); empty and
        // whitespace symbols were already rejected and stay so.
        for bad in ["ab", "eq", "", " ", "\t"] {
            assert!(
                generate_glyph_task("ي", &body_opts(bad)).is_err(),
                "body {bad:?} must be rejected"
            );
            assert!(
                generate_glyph_task("ي", &dot_opts(bad)).is_err(),
                "dot {bad:?} must be rejected"
            );
        }
        // Valid symbols still construct and their exact ideals
        // pass, including the delimiter aliases and a plain
        // punctuation pair.
        for (sym, dot) in [("=", "-"), (",", ":"), (";", "|"), ("%", "+")] {
            let opts = SemanticOptions {
                symbol: Some(sym.to_string()),
                dot_symbol: Some(Some(dot.to_string())),
                ..fast_opts()
            };
            let sem = generate_glyph_task("ي", &opts).unwrap();
            let ideal = plain_rows(&sem).join("\n");
            let result = sem.verify_semantic_answer(&ideal);
            assert_eq!(result.write.verdict, 1.0, "symbol {sym:?} dot {dot:?}");
            assert_eq!(result.classification, "correct-perfect");
            assert!(result.form_issues.is_empty());
        }
    }

    #[test]
    fn unknown_symbol_counts_as_content_mismatch() {
        // Adversarial (2026-12-20 residual audit): the prompt
        // allows only the stated symbol(s) and '.', so a wholly
        // unknown symbol cell differs from the ideal whatever the
        // ideal holds there. Before the fix it was dropped: extra
        // unknown ink on background read as content error 0 and
        // decode distance 0 (verdict was still 0 via the form
        // issue). Now each such cell is exactly one content
        // mismatch plus one form issue -- the same accounting as
        // an unpromised dot symbol, no double content count.
        let sem = generate_glyph_task("K", &fast_opts()).unwrap();
        let ideal = plain_rows(&sem).join("\n");
        let filled = ideal.matches('=').count();
        let background = ideal.matches('.').count();
        assert!(filled > 1 && background > filled);

        // Exact ideal still passes cleanly.
        let result = sem.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert_eq!(mismatches(&result), 0);
        assert!(result.form_issues.is_empty());

        // Unknown symbol as extra ink on background: content now
        // counted, exactly as allowed-symbol extra ink is.
        let answer = replace_first(&ideal, '.', 'X');
        let unknown_extra = sem.verify_semantic_answer(&answer);
        assert_eq!(unknown_extra.write.verdict, 0.0);
        assert_eq!(unknown_extra.write.result, 0.0);
        assert_ne!(unknown_extra.classification, "correct-perfect");
        assert_eq!(mismatches(&unknown_extra), 1, "extra ink counted");
        assert_eq!(unknown_extra.form_issues.len(), 1);
        assert!(
            unknown_extra.form_issues[0].contains("symbol 'X' not allowed"),
            "{:?}",
            unknown_extra.form_issues
        );
        assert_eq!(unknown_extra.decode_distance, Some(1));
        assert!(unknown_extra.write.form_score < 1.0);
        let body_extra = sem.verify_semantic_answer(&replace_first(&ideal, '.', '='));
        assert_eq!(mismatches(&body_extra), 1);
        assert!(body_extra.form_issues.is_empty());
        assert_eq!(
            mismatches(&unknown_extra),
            mismatches(&body_extra),
            "unknown extra ink costs the same content as allowed extra ink"
        );

        // Unknown symbol substituted for body ink: was one content
        // mismatch (dropped cell read empty), stays exactly one.
        let answer = replace_first(&ideal, '=', 'X');
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 1, "no double content count");
        assert_eq!(result.form_issues.len(), 1);
        assert_eq!(result.decode_distance, Some(1));

        // One substitution plus one extra: two of each.
        let answer = replace_first(&replace_first(&ideal, '=', 'X'), '.', 'X');
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 2);
        assert_eq!(result.form_issues.len(), 2);

        // Every body cell unknown: every filled cell mismatches.
        let answer = ideal.replace('=', "X");
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), filled);
        assert_eq!(result.form_issues.len(), filled);

        // Every background cell unknown: the whole background is
        // extra ink. Before the fix this decoded as the exact
        // answer at distance 0; now it is far from every candidate.
        let answer = ideal.replace('.', "X");
        let result = sem.verify_semantic_answer(&answer);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), background);
        assert_eq!(result.form_issues.len(), background);
        assert_eq!(result.decode_distance, Some(background));
        assert_eq!(result.classification, "undecodable");
        assert!(!result.semantic_correct);

        // Unknown characters that are not valid engine tokens
        // (space, tab, canonical delimiters) and letters of the
        // internal alias token ("eq" for '='): same accounting,
        // no panic, never a match with the ideal.
        for ch in [' ', '\t', ',', ':', ';', '|', 'e', 'q'] {
            let answer = replace_first(&ideal, '.', ch);
            let result = sem.verify_semantic_answer(&answer);
            assert_eq!(result.write.verdict, 0.0, "unknown {ch:?}");
            assert_eq!(mismatches(&result), 1, "unknown {ch:?} extra ink");
            assert_eq!(result.form_issues.len(), 1, "unknown {ch:?}");
            let answer = replace_first(&ideal, '=', ch);
            let result = sem.verify_semantic_answer(&answer);
            assert_eq!(mismatches(&result), 1, "unknown {ch:?} substitution");
            assert_eq!(result.form_issues.len(), 1, "unknown {ch:?}");
        }

        // Genuine dot task: unknown extra ink and unknown in place
        // of a dot cell each count once, with a form issue; the
        // promised symbols themselves stay form-clean.
        let sem = generate_glyph_task("ي", &fast_opts()).unwrap();
        let ideal = plain_rows(&sem).join("\n");
        for answer in [
            replace_first(&ideal, '.', 'X'),
            replace_first(&ideal, '-', 'X'),
            replace_first(&ideal, '=', 'X'),
        ] {
            let result = sem.verify_semantic_answer(&answer);
            assert_eq!(result.write.verdict, 0.0);
            assert_ne!(result.classification, "correct-perfect");
            assert_eq!(mismatches(&result), 1);
            assert_eq!(result.form_issues.len(), 1);
            assert!(result.form_issues[0].contains("symbol 'X' not allowed"));
        }
    }

    #[test]
    fn space_glyph_and_blank_word_rejected_cleanly() {
        // Adversarial (2026-12-20 panic residual): the space
        // glyph is all '.' rows, so its ideal is empty and
        // construction used to panic inside `Task::new` ("a
        // task's ideal drawing must not be empty") -- 6 of 540
        // attempts in the complexity prompt audit. Every scale
        // and dot configuration must now be a clean Err, with
        // certification on or off, never a panic and never a
        // silently issued empty task.
        for scale in [1usize, 2, 3] {
            for dot in [
                None,
                Some(None),
                Some(Some("=".to_string())),
                Some(Some("-".to_string())),
            ] {
                let opts = SemanticOptions {
                    scale: Some(scale),
                    dot_symbol: dot,
                    certify: false,
                    ..Default::default()
                };
                let err = generate_glyph_task(" ", &opts).unwrap_err();
                assert!(err.contains("draws no ink"), "scale {scale}: {err}");
            }
        }
        let err = generate_glyph_task(" ", &SemanticOptions::default()).unwrap_err();
        assert!(err.contains("draws no ink"), "{err}");

        // A word of spaces only is the same empty ideal.
        for word in [" ", "  ", "   "] {
            for scale in [1usize, 2] {
                let opts = SemanticOptions {
                    scale: Some(scale),
                    certify: false,
                    ..Default::default()
                };
                let err = generate_word_task(word, &opts).unwrap_err();
                assert!(err.contains("draws no ink"), "word {word:?}: {err}");
            }
        }

        // Composition itself is not rejected: a space is spacing
        // inside a word, and words containing one still build,
        // keep their ink, and pass their exact ideal.
        let (cells, cw, ch) = compose_text(" ", 1, 1).unwrap();
        assert!(cells.is_empty());
        assert_eq!((cw, ch), (5, 7));
        for word in ["A B", " ب", "ب "] {
            let sem = generate_word_task(word, &fast_opts()).unwrap();
            assert!(sem.ideal().n_filled() > 0, "word {word:?}");
            let ideal = plain_rows(&sem).join("\n");
            let result = sem.verify_semantic_answer(&ideal);
            assert_eq!(result.write.verdict, 1.0, "word {word:?}");
            assert!(result.form_issues.is_empty(), "word {word:?}");
        }
    }

    #[test]
    fn missing_internal_dot_is_form_issue_not_panic() {
        // Adversarial (2026-12-20 panic residual): public fields
        // let a hand-built task carry a plain dot symbol with
        // `internal_dot` missing; verification used to feed ""
        // to `Block::new` and panic ("invalid symbol token ''"),
        // including via `verify_semantic_with_checksum`, which
        // delegates here. Now the dot cell is unpromised: one
        // form issue per cell, verdict 0, and the cell is kept
        // for content accounting exactly as an unpromised dot
        // symbol already was.
        //
        // No-dot task (K, '-' configured but unpromised): the
        // exact ideal still passes; a '-' cell is one form
        // issue and one content mismatch, extra or substituted.
        let mut sem = generate_glyph_task("K", &fast_opts()).unwrap();
        assert_eq!(sem.dot_symbol.as_deref(), Some("-"));
        let ideal = plain_rows(&sem).join("\n");
        sem.internal_dot = None;
        let result = sem.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 1.0);
        assert_eq!(result.classification, "correct-perfect");
        assert!(result.form_issues.is_empty());
        for answer in [
            replace_first(&ideal, '.', '-'),
            replace_first(&ideal, '=', '-'),
        ] {
            let result = sem.verify_semantic_answer(&answer);
            assert_eq!(result.write.verdict, 0.0);
            assert_eq!(result.write.result, 0.0);
            assert_eq!(mismatches(&result), 1);
            assert_eq!(result.form_issues.len(), 1);
            assert!(
                result.form_issues[0].contains("symbol '-' not allowed"),
                "{:?}",
                result.form_issues
            );
        }
        // Every background cell '-': all of it is extra ink.
        let background = ideal.matches('.').count();
        let result = sem.verify_semantic_answer(&ideal.replace('.', "-"));
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), background);
        assert_eq!(result.form_issues.len(), background);

        // Dotted task (ي, two dot cells at scale 1): the plain
        // ideal's dot cells reconstruct the token generation
        // stored, so content still matches cell-for-cell, but
        // the broken configuration costs a form issue per dot
        // cell and the verdict -- never a pass, never a panic.
        let mut sem = generate_glyph_task("ي", &fast_opts()).unwrap();
        let ideal = plain_rows(&sem).join("\n");
        assert_eq!(ideal.matches('-').count(), 2);
        sem.internal_dot = None;
        let result = sem.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(result.write.result, 0.0);
        assert_ne!(result.classification, "correct-perfect");
        assert_eq!(mismatches(&result), 0);
        assert_eq!(result.form_issues.len(), 2);
        assert!(
            result
                .form_issues
                .iter()
                .all(|i| i.contains("symbol '-' not allowed")),
            "{:?}",
            result.form_issues
        );
        // One extra '-' on background adds exactly one of each.
        let result = sem.verify_semantic_answer(&replace_first(&ideal, '.', '-'));
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 3);

        // An invalid internal dot token is the same broken
        // configuration, not a panic, whatever its shape.
        for bad in ["", " ", ",", "a b"] {
            let mut sem = generate_glyph_task("ي", &fast_opts()).unwrap();
            sem.internal_dot = Some(bad.to_string());
            let result = sem.verify_semantic_answer(&ideal);
            assert_eq!(result.write.verdict, 0.0, "internal_dot {bad:?}");
            assert_eq!(mismatches(&result), 0, "internal_dot {bad:?}");
            assert_eq!(result.form_issues.len(), 2, "internal_dot {bad:?}");
        }

        // Alias dot symbol (',' stored internally as "comma")
        // with the internal token removed: plain rows still
        // render one ',' per dot cell, and the plain ideal is
        // content-exact with a form issue per dot cell.
        let opts = SemanticOptions {
            dot_symbol: Some(Some(",".to_string())),
            ..fast_opts()
        };
        let mut sem = generate_glyph_task("ي", &opts).unwrap();
        assert_eq!(sem.internal_dot.as_deref(), Some("comma"));
        sem.internal_dot = None;
        let alias_ideal = plain_rows(&sem).join("\n");
        assert_eq!(alias_ideal.matches(',').count(), 2);
        assert!(!alias_ideal.contains("comma"));
        let result = sem.verify_semantic_answer(&alias_ideal);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 0);
        assert_eq!(result.form_issues.len(), 2);

        // Plain dot symbols that need the alias map or cannot be
        // represented at all, with no internal token: kept as
        // one content mismatch plus one form issue, no panic.
        for (plain, ch) in [(",", ','), (" ", ' '), ("|", '|')] {
            let mut sem = generate_glyph_task("K", &fast_opts()).unwrap();
            let k_ideal = plain_rows(&sem).join("\n");
            sem.dot_symbol = Some(plain.to_string());
            sem.internal_dot = None;
            let result = sem.verify_semantic_answer(&replace_first(&k_ideal, '.', ch));
            assert_eq!(result.write.verdict, 0.0, "dot {plain:?}");
            assert_eq!(mismatches(&result), 1, "dot {plain:?}");
            assert_eq!(result.form_issues.len(), 1, "dot {plain:?}");
        }

        // Reconstructed token colliding with a hand-set body
        // token: sentinel keeps the cell a content mismatch
        // instead of letting it pose as body ink.
        let mut sem = generate_glyph_task("K", &fast_opts()).unwrap();
        let k_ideal = plain_rows(&sem).join("\n");
        sem.internal_symbol = "-".to_string();
        sem.internal_dot = None;
        let result = sem.verify_semantic_answer(&replace_first(&k_ideal, '.', '-'));
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1);
        assert!(mismatches(&result) >= 1);
    }

    #[test]
    fn corrupt_internal_body_and_colour_direct_verify_not_panic() {
        // Adversarial (2026-12-20 direct-corrupt residual):
        // public fields let a hand-built task carry a corrupt
        // internal body token or colour; the complexity paths
        // shield it with a repaired clone, but calling
        // `verify_semantic_answer` directly fed the token
        // verbatim to `Block::new` and panicked. Now the token
        // is rebuilt/fallen back exactly as in complexity, one
        // explicit form issue per affected cell, verdict 0,
        // content counted cell for cell. ي at scale 1: 13 body
        // cells, 2 dot cells, 15 filled.
        let sem = generate_glyph_task("ي", &fast_opts()).unwrap();
        let ideal = plain_rows(&sem).join("\n");
        assert_eq!(ideal.matches('=').count(), 13);
        assert_eq!(ideal.matches('-').count(), 2);

        for bad in ["", " ", "a b", ",", "x,y", "\t", "="] {
            let mut sem = sem.clone();
            sem.internal_symbol = bad.to_string();
            // Plain rows and candidate ideal use the rebuilt
            // token too, instead of leaking/panicking.
            assert_eq!(plain_rows(&sem).join("\n"), ideal, "body {bad:?}");
            assert_eq!(sem.candidate_ideal("ي").unwrap(), *sem.ideal());
            let result = sem.verify_semantic_answer(&ideal);
            assert_eq!(result.write.verdict, 0.0, "body {bad:?}");
            assert_eq!(result.write.result, 0.0, "body {bad:?}");
            assert_eq!(result.classification, "correct-imperfect");
            assert!(result.semantic_correct, "body {bad:?}");
            assert_eq!(result.decode_distance, Some(0), "body {bad:?}");
            assert_eq!(mismatches(&result), 0, "body {bad:?}");
            assert_eq!(result.form_issues.len(), 13, "body {bad:?}");
            assert!(
                result
                    .form_issues
                    .iter()
                    .all(|i| i.contains("invalid internal symbol token")),
                "body {bad:?}: {:?}",
                result.form_issues
            );
            assert_eq!(result.write.form_issue_count, 13, "body {bad:?}");
            assert!(result.write.form_score < 1.0, "body {bad:?}");
            // One extra body cell on background: one more of each.
            let result = sem.verify_semantic_answer(&replace_first(&ideal, '.', '='));
            assert_eq!(result.write.verdict, 0.0, "body {bad:?}");
            assert_eq!(mismatches(&result), 1, "body {bad:?}");
            assert_eq!(result.form_issues.len(), 14, "body {bad:?}");
        }

        // Alias body symbol (',' stored internally as "comma")
        // with a corrupt internal token: rebuilt as "comma".
        let opts = SemanticOptions {
            symbol: Some(",".to_string()),
            dot_symbol: Some(Some(":".to_string())),
            ..fast_opts()
        };
        let mut sem = generate_glyph_task("ي", &opts).unwrap();
        assert_eq!(sem.internal_symbol, "comma");
        let alias_ideal = plain_rows(&sem).join("\n");
        assert_eq!(alias_ideal.matches(',').count(), 13);
        sem.internal_symbol = "".to_string();
        let result = sem.verify_semantic_answer(&alias_ideal);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 0);
        assert_eq!(result.form_issues.len(), 13);

        // Plain body symbol that cannot be represented at all
        // (space) with a corrupt internal token: sentinel, so
        // every body cell is one form issue and one content
        // mismatch, never a panic or a match. K has 14 body cells.
        let mut sem = generate_glyph_task("K", &fast_opts()).unwrap();
        let k_ideal = plain_rows(&sem).join("\n");
        assert_eq!(k_ideal.matches('=').count(), 14);
        sem.symbol = " ".to_string();
        sem.internal_symbol = "".to_string();
        let result = sem.verify_semantic_answer(&k_ideal.replace('=', " "));
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 14);
        assert_eq!(result.form_issues.len(), 14);

        for bad in ["", " ", "a b", ",", "x=y"] {
            let mut sem = generate_glyph_task("ي", &fast_opts()).unwrap();
            sem.color = bad.to_string();
            assert_eq!(sem.candidate_ideal("ي").unwrap(), *sem.ideal());
            let result = sem.verify_semantic_answer(&ideal);
            assert_eq!(result.write.verdict, 0.0, "colour {bad:?}");
            assert_eq!(result.write.result, 0.0, "colour {bad:?}");
            assert_eq!(result.classification, "correct-imperfect");
            assert_eq!(mismatches(&result), 0, "colour {bad:?}");
            assert_eq!(result.form_issues.len(), 15, "colour {bad:?}");
            assert!(
                result
                    .form_issues
                    .iter()
                    .all(|i| i.contains("invalid colour token")),
                "colour {bad:?}: {:?}",
                result.form_issues
            );
            assert_eq!(result.write.form_issue_count, 15, "colour {bad:?}");
        }

        // Corrupt colour with an unknown-symbol cell: the
        // unknown cell takes its colour issue plus its unknown
        // issue (15 filled cells, 16 issues, 1 mismatch).
        let mut sem = generate_glyph_task("K", &fast_opts()).unwrap();
        sem.color = "".to_string();
        let result = sem.verify_semantic_answer(&replace_first(&k_ideal, '.', 'X'));
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 1);
        assert_eq!(result.form_issues.len(), 16);

        // All three corrupt together: per-field accounting,
        // 15 colour + 13 body + 2 dot = 30 issues, content exact.
        let mut sem = generate_glyph_task("ي", &fast_opts()).unwrap();
        sem.internal_symbol = "".to_string();
        sem.color = "a b".to_string();
        sem.internal_dot = Some("".to_string());
        let result = sem.verify_semantic_answer(&ideal);
        assert_eq!(result.write.verdict, 0.0);
        assert_eq!(mismatches(&result), 0);
        assert_eq!(result.form_issues.len(), 30);
        let count = |needle: &str| {
            result
                .form_issues
                .iter()
                .filter(|i| i.contains(needle))
                .count()
        };
        assert_eq!(count("invalid colour token"), 15);
        assert_eq!(count("invalid internal symbol token"), 13);
        assert_eq!(count("symbol '-' not allowed"), 2);

        // A corrupt token no answer cell uses takes no issue
        // (same rule as a corrupt dot token): an all-background
        // answer still loses the verdict on content alone.
        let blank = ideal.replace(['=', '-'], ".");
        for corrupt in ["body", "colour"] {
            let mut sem = generate_glyph_task("ي", &fast_opts()).unwrap();
            if corrupt == "body" {
                sem.internal_symbol = "".to_string();
            } else {
                sem.color = "".to_string();
            }
            let result = sem.verify_semantic_answer(&blank);
            assert_eq!(result.write.verdict, 0.0, "{corrupt}");
            assert_eq!(mismatches(&result), 15, "{corrupt}");
            assert!(result.form_issues.is_empty(), "{corrupt}");
        }
    }

    #[test]
    fn render_text_drawing_corrupt_tokens_and_empty_text_are_errors() {
        // Adversarial (2026-12-20 direct-corrupt residual):
        // `render_text_drawing` returns `Result`, yet a corrupt
        // colour/symbol/dot token panicked inside `Block::new`,
        // and a corrupt token with no ink of its kind was
        // silently accepted. Empty text must be a clean Err
        // (never the inclusive-bbox subtraction underflowing).
        for bad in ["", " ", "a b", ",", "="] {
            for text in ["K", " "] {
                let err = render_text_drawing(text, 20, 20, 1, bad, None, "red", 1).unwrap_err();
                assert!(
                    err.contains("invalid symbol token"),
                    "{text:?} {bad:?}: {err}"
                );
                let err = render_text_drawing(text, 20, 20, 1, "eq", None, bad, 1).unwrap_err();
                assert!(
                    err.contains("invalid colour token"),
                    "{text:?} {bad:?}: {err}"
                );
            }
            for text in ["ي", "K"] {
                let err =
                    render_text_drawing(text, 20, 20, 1, "eq", Some(bad), "red", 1).unwrap_err();
                assert!(
                    err.contains("invalid dot symbol token"),
                    "{text:?} {bad:?}: {err}"
                );
            }
        }
        // Empty text, zero grid, zero scale: clean errors.
        let err = render_text_drawing("", 20, 20, 1, "eq", None, "red", 1).unwrap_err();
        assert!(err.contains("cannot compose empty text"), "{err}");
        assert!(render_text_drawing("K", 0, 0, 1, "eq", None, "red", 1).is_err());
        assert!(render_text_drawing("K", 20, 20, 0, "eq", None, "red", 1).is_err());
        // A corrupt colour in generation options is a clean
        // construction error now, not a panic inside rendering.
        let opts = SemanticOptions {
            color: "a b".to_string(),
            ..fast_opts()
        };
        let err = generate_glyph_task("K", &opts).unwrap_err();
        assert!(err.contains("invalid colour token"), "{err}");

        // Valid renders are unchanged, multi-character tokens
        // included; a space text is legitimately empty ink.
        let (drawing, bbox) =
            render_text_drawing("ي", 20, 20, 1, "eq", Some("-"), "red", 1).unwrap();
        assert_eq!(drawing.n_filled(), 15);
        assert_eq!(bbox, (6, 5, 12, 13));
        let (drawing, bbox) =
            render_text_drawing("K", 20, 20, 1, "comma", Some("colon"), "crimson", 1).unwrap();
        assert_eq!(drawing.n_filled(), 14);
        assert_eq!(bbox, (7, 6, 11, 12));
        let (drawing, bbox) = render_text_drawing(" ", 20, 20, 1, "eq", None, "red", 1).unwrap();
        assert_eq!(drawing.n_filled(), 0);
        assert_eq!(bbox, (7, 6, 11, 12));
    }

    #[test]
    fn zero_task_dimensions_and_huge_scale_spacing_do_not_panic() {
        // The documented residual of
        // semantic-direct-corrupt-fix-20261220.md: hand-built
        // zero task.width/height panicked building the answer
        // drawing; huge scale/spacing overflowed compose_text.
        let mut sem = generate_glyph_task("K", &fast_opts()).unwrap();
        let ideal = plain_rows(&sem).join("\n");
        let exact = sem.verify_semantic_answer(&ideal);
        assert_eq!(
            (
                exact.write.verdict,
                exact.write.content_score,
                exact.write.form_score
            ),
            (1.0, 1.0, 1.0)
        );
        for (w, h) in [(0, 25), (20, 0), (0, 0)] {
            sem.task.width = w;
            sem.task.height = h;
            let result = sem.verify_semantic_answer(&ideal);
            assert_eq!(result.write.verdict, 0.0, "{w}x{h}");
            assert_eq!(result.write.result, 0.0, "{w}x{h}");
            assert_eq!(result.classification, "undecodable", "{w}x{h}");
            assert_eq!(result.form_issues.len(), 1, "{w}x{h}");
            assert!(sem.candidate_ideal("K").is_err(), "{w}x{h}");
        }
        sem.task.width = 20;
        sem.task.height = 25;
        sem.scale = usize::MAX;
        assert!(sem.candidate_ideal("K").is_err());
        // Huge scale/spacing: clean Err from every entry point,
        // including no-ink text (dimension overflow) and a
        // single glyph (spacing advance overflow).
        assert!(compose_text("K", usize::MAX, 1).is_err());
        assert!(compose_text(" ", usize::MAX, 1).is_err());
        assert!(compose_text("KK", 1, usize::MAX).is_err());
        assert!(compose_text("K", 100_000, 1).is_err()); // over cell cap
        assert!(render_text_drawing("K", 20, 20, usize::MAX, "eq", None, "red", 1).is_err());
        assert!(render_text_drawing("KK", 20, 20, 1, "eq", None, "red", usize::MAX).is_err());
        // Valid composition unchanged.
        let (cells, w, h) = compose_text("K", 1, 1).unwrap();
        assert_eq!((cells.len(), w, h), (14, 5, 7));
    }

    #[test]
    fn seed_placement_breaks_k4iii_collision_pair() {
        // K4(iii) fresh-seed sample (seed_start 900241): battery
        // seeds 900279 and 900435 both drew glyph 'ن' at 17x17
        // with symbol '+' and produced a byte-identical prompt
        // and ideal, because the seed never entered either.
        // Same content, same grid, same symbol -- only the seed
        // differs -- must now usually be a different task, and
        // is for this pair.
        let opts = |seed| SemanticOptions {
            symbol: Some("+".to_string()),
            scale: Some(1),
            width: Some(17),
            height: Some(17),
            seed,
            ..Default::default()
        };
        let a = generate_glyph_task("ن", &opts(900_279)).unwrap();
        let b = generate_glyph_task("ن", &opts(900_435)).unwrap();
        assert_ne!(a.prompt(), b.prompt(), "collision pair prompts");
        assert_ne!(plain_rows(&a), plain_rows(&b), "collision pair ideals");
        assert_ne!(a.bbox, b.bbox, "collision pair placements");
        for sem in [&a, &b] {
            // Certified unique ideal, no leak, seed not in prompt,
            // prompt states this task's own block coordinates.
            assert!(sem.task.unique, "{}", sem.task.uniqueness_detail);
            assert!(leak_check(sem).is_empty());
            assert!(!sem.prompt().contains("900279"));
            assert!(!sem.prompt().contains("900435"));
            let (x0, y0, x1, y1) = sem.bbox;
            assert!(
                sem.prompt()
                    .contains(&format!("is exactly x {x0} to {x1}, y {y0} to {y1}")),
                "{}",
                sem.prompt()
            );
            // Scoring semantics for the given task: the ideal
            // answer is correct-perfect, decode distance 0, and
            // candidate_ideal(answer) reproduces the ideal.
            assert_eq!(sem.candidate_ideal("ن").unwrap(), *sem.ideal());
            let result = sem.verify_semantic_answer(&plain_rows(sem).join("\n"));
            assert_eq!(result.classification, "correct-perfect");
            assert_eq!(result.write.verdict, 1.0);
            assert!(result.semantic_correct);
            assert_eq!(result.decode_distance, Some(0));
        }
        // Determinism: same seed, same task, byte for byte.
        let a2 = generate_glyph_task("ن", &opts(900_279)).unwrap();
        assert_eq!(a.prompt(), a2.prompt());
        assert_eq!(plain_rows(&a), plain_rows(&a2));
        assert_eq!(a.bbox, a2.bbox);
        // Seed 0 stays the canonical centred task.
        let centred = generate_glyph_task("ن", &opts(0)).unwrap();
        assert_eq!(centred.bbox, (5, 4, 11, 12));
    }

    #[test]
    fn seed_placement_expands_distinct_space() {
        // 'ن' at 17x17 scale 1 has 11 x 9 = 99 placements.
        // 99 consecutive seeds must spread over a large share of
        // them (uniform hash: ~63 distinct expected); before the
        // fix all 99 prompts were identical.
        let mut prompts = std::collections::HashSet::new();
        let mut bboxes = std::collections::HashSet::new();
        for seed in 1..=99u64 {
            let opts = SemanticOptions {
                symbol: Some("+".to_string()),
                scale: Some(1),
                width: Some(17),
                height: Some(17),
                seed,
                certify: false,
                ..Default::default()
            };
            let sem = generate_glyph_task("ن", &opts).unwrap();
            prompts.insert(sem.prompt().to_string());
            bboxes.insert(sem.bbox);
        }
        assert_eq!(prompts.len(), bboxes.len());
        assert!(
            prompts.len() >= 50,
            "only {} distinct prompts from 99 seeds",
            prompts.len()
        );
    }

    #[test]
    fn seed_placement_never_states_arithmetic_answer() {
        // Answer 6 at 17x17 scale 1: the centred block starts at
        // x 6, so seed 0 is a leak rejection. Nonzero seeds must
        // choose a placement whose coordinates never state 6 --
        // placement rescues the task instead of rejecting more.
        let opts = |seed| SemanticOptions {
            scale: Some(1),
            width: Some(17),
            height: Some(17),
            seed,
            certify: false,
            ..Default::default()
        };
        assert!(generate_arithmetic_task(16, 10, "-", &opts(0)).is_err());
        for seed in 1..=50u64 {
            let sem = generate_arithmetic_task(16, 10, "-", &opts(seed)).unwrap();
            assert_eq!(sem.answer_text, "6");
            let (x0, y0, x1, y1) = sem.bbox;
            assert!(
                ![x0, y0, x1, y1].contains(&6),
                "seed {seed}: bbox {:?} states the answer",
                sem.bbox
            );
            assert!(leak_check(&sem).is_empty(), "seed {seed}");
            assert_eq!(sem.candidate_ideal("6").unwrap(), *sem.ideal());
        }
    }
}
