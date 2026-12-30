//! Parser correspondence tests: the compiled-code mirror of the
//! answer-parsing section of `lean/RustCorrespondence.lean`
//! (`parseWordLines` / `parseSymbolLines` and their theorems).
//!
//! Each test names the Lean theorem(s) it mirrors. The Lean model
//! is at the token/cell level (string splitting/trimming is its
//! stated boundary); these tests exercise the real strings, so
//! the two together cover what neither covers alone. Model ≠
//! code: this is correspondence by construction + tests, not a
//! refinement proof.
//!
//! Deterministic pseudo-random inputs only (fixed-seed xorshift,
//! no new dependencies): a failure reproduces exactly.

use engine_core::blocks::{is_valid_token, Block, Drawing};
use engine_core::py_splitlines;
use engine_verify::verify::{
    format_drawing, parse_answer_lines, parse_answer_text, parse_symbol_answer, parse_symbol_lines,
    COLOR_CODES_FALLBACK,
};

/// Fixed-seed xorshift64*: deterministic across runs/platforms.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

fn strings(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}

/// Lean `parseWordLines_shape` / `parseSymbolLines_shape`:
/// the grid is exactly `height × width`, blocks at their coords.
fn assert_shape(drawing: &Drawing, width: usize, height: usize) {
    assert_eq!(drawing.width, width);
    assert_eq!(drawing.height, height);
    assert_eq!(drawing.cells.len(), height);
    for (y, row) in drawing.cells.iter().enumerate() {
        assert_eq!(row.len(), width, "row {y}");
        for (x, cell) in row.iter().enumerate() {
            if let Some(block) = cell {
                assert_eq!((block.x, block.y), (x, y));
                assert!(is_valid_token(&block.color), "colour {:?}", block.color);
                assert!(is_valid_token(&block.symbol), "symbol {:?}", block.symbol);
            }
        }
    }
}

/// Symbol-format rendering via the same table the parser uses
/// (engine-text's `try_format_drawing_symbol` is the product
/// surface; engine-verify must not depend on engine-text).
/// `None` for a colour with no code — the Rust `Err` case.
fn format_symbol(drawing: &Drawing) -> Option<Vec<String>> {
    let mut rows = Vec::new();
    for row in &drawing.cells {
        let mut line = String::new();
        for cell in row {
            match cell {
                None => line.push_str(".."),
                Some(block) => {
                    let code = COLOR_CODES_FALLBACK
                        .iter()
                        .find(|(colour, _)| *colour == block.color)
                        .map(|(_, code)| *code)?;
                    if block.symbol.chars().count() != 1 {
                        return None;
                    }
                    line.push_str(code);
                    line.push_str(&block.symbol);
                }
            }
        }
        rows.push(line);
    }
    Some(rows)
}

const SOUP: &[char] = &[
    'r', 'e', 'd', 'b', 'l', 'u', 'R', 'B', 'P', 'Z', '*', '#', '@', '=', ',', '.', ' ', '\t',
    '\n', '\r', '|', ';', ':', '🙂', 'ي', '\u{2028}',
];

fn soup_text(rng: &mut Rng, max_len: usize) -> String {
    let len = rng.below(max_len + 1);
    (0..len).map(|_| *rng.pick(SOUP)).collect()
}

/// A mostly-valid answer of exactly `width`x`height`, with
/// 0-2 random character mutations. Pure soup essentially
/// never reaches the issue-free branch (measured 2026-12-20:
/// 0/4000 clean and 0 blocks at all in word format, 0/4000
/// clean in symbol format), so half the adversarial cases
/// are structured; the counters asserted below keep that
/// branch from silently going dead again.
fn structured_word(rng: &mut Rng, width: usize, height: usize) -> String {
    let cells = ["red=*", "blue=#", ".", "red=*", "blue=#"];
    let lines: Vec<String> = (0..height)
        .map(|_| {
            (0..width)
                .map(|_| *rng.pick(&cells))
                .collect::<Vec<_>>()
                .join(",")
        })
        .collect();
    mutate_chars(rng, lines.join("\n"))
}

fn structured_symbol(rng: &mut Rng, width: usize, height: usize) -> String {
    let pairs = ["R*", "B#", "..", "R*", "B#"];
    let lines: Vec<String> = (0..height)
        .map(|_| (0..width).map(|_| *rng.pick(&pairs)).collect::<String>())
        .collect();
    mutate_chars(rng, lines.join("\n"))
}

fn mutate_chars(rng: &mut Rng, text: String) -> String {
    let mut chars: Vec<char> = text.chars().collect();
    for _ in 0..rng.below(3) {
        if chars.is_empty() {
            break;
        }
        let at = rng.below(chars.len());
        chars[at] = *rng.pick(SOUP);
    }
    chars.into_iter().collect()
}

/// Mirrors: shape totality, block-in-vocabulary (a), issue-free
/// ⇒ exact line/cell counts (d), wrong counts ⇒ issues,
/// format→parse round trip from an issue-free parse (e).
/// Word format, constrained and unconstrained, adversarial text.
#[test]
fn word_adversarial_shape_vocab_counts_roundtrip() {
    let colours = strings(&["red", "blue"]);
    let alphabet = strings(&["*", "#"]);
    let mut rng = Rng(0x2026_1219_0001);
    let (mut clean_cases, mut total_blocks) = (0usize, 0usize);
    for case in 0..4000 {
        let width = 1 + rng.below(8);
        let height = 1 + rng.below(8);
        let text = if case % 2 == 0 {
            soup_text(&mut rng, 120)
        } else {
            structured_word(&mut rng, width, height)
        };
        let constrained = case % 2 == 0;
        let alpha: Option<&[String]> = if constrained { Some(&alphabet) } else { None };
        let (drawing, issues) = parse_answer_text(&text, width, height, alpha, &colours);
        clean_cases += issues.is_empty() as usize;
        total_blocks += drawing.cells.iter().flatten().flatten().count();
        assert_shape(&drawing, width, height);
        for row in &drawing.cells {
            for cell in row.iter().flatten() {
                assert!(colours.contains(&cell.color), "case {case}: {cell:?}");
                if constrained {
                    assert!(alphabet.contains(&cell.symbol), "case {case}: {cell:?}");
                } else {
                    assert!(is_valid_token(&cell.symbol), "case {case}: {cell:?}");
                }
            }
        }
        let lines = py_splitlines(&text);
        if lines.len() != height {
            assert!(!issues.is_empty(), "case {case}: line count, {text:?}");
        }
        for line in lines.iter().take(height) {
            let cells = if line.is_empty() {
                0
            } else {
                line.split(',').count()
            };
            if cells != width {
                assert!(!issues.is_empty(), "case {case}: cell count, {text:?}");
            }
        }
        if issues.is_empty() {
            assert_eq!(lines.len(), height, "case {case}");
            let (again, again_issues) =
                parse_answer_lines(&format_drawing(&drawing), width, height, alpha, &colours);
            assert!(again_issues.is_empty(), "case {case}: {again_issues:?}");
            assert_eq!(again, drawing, "case {case}");
        }
    }
    // Coverage floor: the issue-free round-trip branch above
    // and block production must actually happen (soup alone
    // measured 0 clean / 0 blocks in 4000 cases).
    println!("word adversarial: clean={clean_cases}/4000 blocks={total_blocks}");
    assert!(clean_cases >= 300, "clean branch starved: {clean_cases}");
    assert!(
        total_blocks >= 3000,
        "block production starved: {total_blocks}"
    );
}

/// Same mirror set, symbol format.
#[test]
fn symbol_adversarial_shape_vocab_counts_roundtrip() {
    let colours = strings(&["red", "blue"]);
    let symbols = strings(&["*", "#"]);
    let mut rng = Rng(0x2026_1219_0002);
    let (mut clean_cases, mut total_blocks) = (0usize, 0usize);
    for case in 0..4000 {
        let width = 1 + rng.below(8);
        let height = 1 + rng.below(8);
        let text = if case % 2 == 0 {
            soup_text(&mut rng, 120)
        } else {
            structured_symbol(&mut rng, width, height)
        };
        let constrained = case % 2 == 0;
        let syms: Option<&[String]> = if constrained { Some(&symbols) } else { None };
        let (drawing, issues) = parse_symbol_answer(&text, width, height, &colours, syms);
        clean_cases += issues.is_empty() as usize;
        total_blocks += drawing.cells.iter().flatten().flatten().count();
        assert_shape(&drawing, width, height);
        for row in &drawing.cells {
            for cell in row.iter().flatten() {
                assert!(colours.contains(&cell.color), "case {case}: {cell:?}");
                assert_eq!(cell.symbol.chars().count(), 1, "case {case}: {cell:?}");
                if constrained {
                    assert!(symbols.contains(&cell.symbol), "case {case}: {cell:?}");
                } else {
                    assert_ne!(cell.symbol, ".", "case {case}");
                    assert!(is_valid_token(&cell.symbol), "case {case}: {cell:?}");
                }
            }
        }
        let lines = py_splitlines(&text);
        if lines.len() != height {
            assert!(!issues.is_empty(), "case {case}: line count, {text:?}");
        }
        for line in lines.iter().take(height) {
            if line.chars().count() != 2 * width {
                assert!(!issues.is_empty(), "case {case}: char count, {text:?}");
            }
        }
        if issues.is_empty() {
            assert_eq!(lines.len(), height, "case {case}");
            for line in &lines {
                assert_eq!(line.chars().count(), 2 * width, "case {case}");
            }
            let formatted = format_symbol(&drawing).expect("parsed blocks have table codes");
            let (again, again_issues) =
                parse_symbol_lines(&formatted, width, height, &colours, syms);
            assert!(again_issues.is_empty(), "case {case}: {again_issues:?}");
            assert_eq!(again, drawing, "case {case}");
        }
    }
    println!("symbol adversarial: clean={clean_cases}/4000 blocks={total_blocks}");
    assert!(clean_cases >= 300, "clean branch starved: {clean_cases}");
    assert!(
        total_blocks >= 3000,
        "block production starved: {total_blocks}"
    );
}

/// Mirrors (b)/(c) word cells: malformed and out-of-vocabulary
/// cells yield an empty cell AND an issue, never a block;
/// empty/`.` cells yield empty with no issue. Includes the
/// degenerate-vocabulary `try_new` cases
/// (`degenerate_vocabulary_is_issue_not_block`).
#[test]
fn word_rejected_cells_issue_never_block_empty_cells_clean() {
    let colours = strings(&["red", "blue"]);
    let alphabet = strings(&["*", "#"]);
    // Malformed / colour / symbol / empty symbol / empty colour.
    for text in ["bogus", "pink=*", "red=@", "red=", "=*"] {
        let (drawing, issues) = parse_answer_text(text, 1, 1, Some(&alphabet), &colours);
        assert!(!issues.is_empty(), "{text:?} must issue");
        assert_eq!(drawing.cells[0][0], None, "{text:?} must not block");
    }
    // Unconstrained: '=' and space are not valid tokens.
    for text in ["red==", "red=a b"] {
        let (drawing, issues) = parse_answer_text(text, 1, 1, None, &colours);
        assert!(!issues.is_empty(), "{text:?} must issue");
        assert_eq!(drawing.cells[0][0], None, "{text:?} must not block");
    }
    // Degenerate colour vocabulary: listed, still not a block.
    let degenerate = strings(&["re d"]);
    let (drawing, issues) = parse_answer_text("red=*", 1, 1, Some(&alphabet), &degenerate);
    assert!(!issues.is_empty());
    assert_eq!(drawing.cells[0][0], None);
    // Degenerate alphabet: "=" listed, still not a block.
    let bad_alpha = strings(&["="]);
    let (drawing, issues) = parse_answer_text("red==", 1, 1, Some(&bad_alpha), &colours);
    assert!(!issues.is_empty());
    assert_eq!(drawing.cells[0][0], None);
    // Empty cells are clean: ".", trimmed blank, "," at width 2.
    for (text, width) in [(".", 1), (" . ", 1), (" ", 1), (",", 2), (".,.", 2)] {
        let (drawing, issues) = parse_answer_text(text, width, 1, Some(&alphabet), &colours);
        assert!(
            issues.iter().all(|i| i.starts_with("form-only:")),
            "{text:?}: {issues:?}"
        );
        assert!(drawing.cells[0].iter().all(|c| c.is_none()));
    }
    // But a wholly empty line is ZERO cells (count issue), not
    // one empty cell — the string-mechanics boundary, pinned.
    let (drawing, issues) = parse_answer_text("", 1, 1, Some(&alphabet), &colours);
    assert!(!issues.is_empty());
    assert_eq!(drawing.cells[0][0], None);
}

/// Mirrors (b)/(c) symbol pairs, the trailing-period and
/// extra-pair best-effort behaviour, and
/// `dot_symbol_constrained_vs_unconstrained`.
#[test]
fn symbol_rejected_pairs_issue_never_block_dotdot_clean() {
    let colours = strings(&["red", "blue"]);
    let symbols = strings(&["*", "#"]);
    for text in ["P*", "Z*", "R@", ".R", "R ", "R|"] {
        let (drawing, issues) = parse_symbol_answer(text, 1, 1, &colours, Some(&symbols));
        assert!(!issues.is_empty(), "{text:?} must issue");
        assert_eq!(drawing.cells[0][0], None, "{text:?} must not block");
    }
    // Degenerate alphabet: "=" listed, try_new still rejects.
    let bad_symbols = strings(&["="]);
    let (drawing, issues) = parse_symbol_answer("R=", 1, 1, &colours, Some(&bad_symbols));
    assert!(!issues.is_empty());
    assert_eq!(drawing.cells[0][0], None);
    // ".." is a clean empty cell.
    let (drawing, issues) = parse_symbol_answer("..", 1, 1, &colours, Some(&symbols));
    assert!(issues.is_empty(), "{issues:?}");
    assert_eq!(drawing.cells[0][0], None);
    // "R.": accepted constrained iff "." is listed, rejected
    // unconstrained.
    let dot_symbols = strings(&["."]);
    let (drawing, issues) = parse_symbol_answer("R.", 1, 1, &colours, Some(&dot_symbols));
    assert!(issues.is_empty(), "{issues:?}");
    assert_eq!(drawing.cells[0][0].as_ref().unwrap().symbol, ".");
    let (drawing, issues) = parse_symbol_answer("R.", 1, 1, &colours, None);
    assert!(!issues.is_empty());
    assert_eq!(drawing.cells[0][0], None);
    // Trailing period: best-effort grid equals the clean parse,
    // issues non-empty (content/form separation).
    let (clean, clean_issues) = parse_symbol_answer("R*", 1, 1, &colours, Some(&symbols));
    let (slipped, slipped_issues) = parse_symbol_answer("R*.", 1, 1, &colours, Some(&symbols));
    assert!(clean_issues.is_empty());
    assert_eq!(slipped, clean);
    assert!(!slipped_issues.is_empty());
    assert!(
        slipped_issues[0].contains("trailing period"),
        "{slipped_issues:?}"
    );
    // Extra pair beyond width: counted, not parsed.
    let (drawing, issues) = parse_symbol_answer("R*B#", 1, 1, &colours, Some(&symbols));
    assert!(!issues.is_empty());
    assert_eq!(drawing, clean);
    // Short/odd lines issue; parsed prefix is best-effort.
    let (drawing, issues) = parse_symbol_answer("R", 1, 1, &colours, Some(&symbols));
    assert!(!issues.is_empty());
    assert_eq!(drawing.cells[0][0], None);
    let (drawing, issues) = parse_symbol_answer("R*X", 1, 1, &colours, Some(&symbols));
    assert!(!issues.is_empty());
    assert_eq!(drawing, clean);
}

/// Mirrors `parseWordLines_format_roundtrip` (e) on random
/// in-vocabulary drawings, both modes; an out-of-vocabulary
/// block formats fine but parses back to an issue + empty cell.
#[test]
fn word_format_parse_roundtrip_random_drawings() {
    let colours = strings(&["red", "blue", "green"]);
    let alphabet = strings(&["*", "#", "+", "ab", "🙂"]);
    let mut rng = Rng(0x2026_1219_0003);
    for case in 0..1000 {
        let width = 1 + rng.below(10);
        let height = 1 + rng.below(10);
        let mut blocks = Vec::new();
        for y in 0..height {
            for x in 0..width {
                if rng.below(2) == 0 {
                    blocks.push(Block::new(
                        x,
                        y,
                        rng.pick(&colours).clone(),
                        rng.pick(&alphabet).clone(),
                    ));
                }
            }
        }
        let drawing = Drawing::from_cells(width, height, blocks);
        let lines = format_drawing(&drawing);
        for alpha in [Some(&alphabet[..]), None] {
            let (parsed, issues) = parse_answer_lines(&lines, width, height, alpha, &colours);
            assert!(issues.is_empty(), "case {case}: {issues:?}");
            assert_eq!(parsed, drawing, "case {case}");
        }
    }
    // Out-of-vocabulary colour: no silent round trip.
    let drawing = Drawing::from_cells(1, 1, [Block::new(0, 0, "pink", "*")]);
    let (parsed, issues) = parse_answer_lines(&format_drawing(&drawing), 1, 1, None, &colours);
    assert!(!issues.is_empty());
    assert_eq!(parsed.cells[0][0], None);
}

/// Mirrors `parseSymbolLines_format_roundtrip` (e) and
/// `symbol_format_colour_without_code_fails`.
#[test]
fn symbol_format_parse_roundtrip_random_drawings() {
    let colours = strings(&["red", "blue", "green", "black", "white"]);
    let symbols = strings(&["*", "#", "@", "A"]);
    let mut rng = Rng(0x2026_1219_0004);
    for case in 0..1000 {
        let width = 1 + rng.below(10);
        let height = 1 + rng.below(10);
        let mut blocks = Vec::new();
        for y in 0..height {
            for x in 0..width {
                if rng.below(2) == 0 {
                    blocks.push(Block::new(
                        x,
                        y,
                        rng.pick(&colours).clone(),
                        rng.pick(&symbols).clone(),
                    ));
                }
            }
        }
        let drawing = Drawing::from_cells(width, height, blocks);
        let lines = format_symbol(&drawing).expect("table colours, 1-char symbols");
        for syms in [Some(&symbols[..]), None] {
            let (parsed, issues) = parse_symbol_lines(&lines, width, height, &colours, syms);
            assert!(issues.is_empty(), "case {case}: {issues:?}");
            assert_eq!(parsed, drawing, "case {case}");
        }
    }
    // No table code: formatting fails (Err in engine-text), and
    // the Lean model's '?' sentinel parses as unknown letter.
    let drawing = Drawing::from_cells(1, 1, [Block::new(0, 0, "pink", "*")]);
    assert_eq!(format_symbol(&drawing), None);
    let (parsed, issues) = parse_symbol_answer("?*", 1, 1, &strings(&["pink"]), Some(&symbols));
    assert!(!issues.is_empty());
    assert_eq!(parsed.cells[0][0], None);
}

/// Mirrors (d) contrapositive systematically, both formats:
/// every wrong line/cell/char count issues, shape stays exact,
/// extra lines/cells are counted not parsed
/// (`extra_malformed_cell_counted_not_parsed`).
#[test]
fn wrong_counts_always_issue_shape_exact() {
    let colours = strings(&["red", "blue"]);
    let alphabet = strings(&["*", "#"]);
    // Word: 2x2 clean base.
    let clean = strings(&["red=*,.", ".,blue=#"]);
    let (base, issues) = parse_answer_lines(&clean, 2, 2, Some(&alphabet), &colours);
    assert!(issues.is_empty(), "{issues:?}");
    let word_variants: Vec<Vec<String>> = vec![
        strings(&["red=*,."]),                      // missing line
        strings(&["red=*,.", ".,blue=#", "bogus"]), // extra line, unparsed
        strings(&["red=*", ".,blue=#"]),            // too few cells
        strings(&["red=*,.,bogus", ".,blue=#"]),    // extra malformed cell
        strings(&["red=*,.", ""]),                  // empty line = 0 cells
        vec![],                                     // no lines
    ];
    // Exact issue counts per defect, pinned: a missing line
    // cascades (line-count issue + one cell-count issue per
    // absent line), every other single defect reports once.
    // Form scoring counts issues, so a change here is a
    // form-score change, not a detail.
    let word_issue_counts = [2, 1, 1, 1, 1, 3];
    for (lines, expected) in word_variants.iter().zip(word_issue_counts) {
        let (drawing, issues) = parse_answer_lines(lines, 2, 2, Some(&alphabet), &colours);
        assert_eq!(issues.len(), expected, "{lines:?} issues {issues:?}");
        assert_shape(&drawing, 2, 2);
    }
    // Extra line / extra cell do not poison the best-effort grid.
    for lines in [&word_variants[1], &word_variants[3]] {
        let (drawing, _) = parse_answer_lines(lines, 2, 2, Some(&alphabet), &colours);
        assert_eq!(drawing, base, "{lines:?}");
    }
    // Symbol: 2x2 clean base.
    let clean = strings(&["R*..", "..B#"]);
    let (base, issues) = parse_symbol_lines(&clean, 2, 2, &colours, Some(&alphabet));
    assert!(issues.is_empty(), "{issues:?}");
    let symbol_variants: Vec<Vec<String>> = vec![
        strings(&["R*.."]),                 // missing line
        strings(&["R*..", "..B#", "ZZZZ"]), // extra line, unparsed
        strings(&["R*.", "..B#"]),          // 3 chars
        strings(&["R*...", "..B#"]),        // 5 chars, trailing period
        strings(&["R*..X", "..B#"]),        // 5 chars, no trailing period
        strings(&["R*..B#", "..B#"]),       // extra pair
        strings(&["R*..", ""]),             // empty line
        vec![],                             // no lines
    ];
    let symbol_issue_counts = [2, 1, 1, 1, 1, 1, 1, 3];
    for (lines, expected) in symbol_variants.iter().zip(symbol_issue_counts) {
        let (drawing, issues) = parse_symbol_lines(lines, 2, 2, &colours, Some(&alphabet));
        assert_eq!(issues.len(), expected, "{lines:?} issues {issues:?}");
        assert_shape(&drawing, 2, 2);
    }
    for lines in [&symbol_variants[1], &symbol_variants[5]] {
        let (drawing, _) = parse_symbol_lines(lines, 2, 2, &colours, Some(&alphabet));
        assert_eq!(drawing, base, "{lines:?}");
    }
}

/// Mirrors the bad-cell propagation theorems: one rejected cell
/// inside the shape, at a random position in an otherwise clean
/// answer, always issues and empties exactly that cell; the
/// rest of the grid is unchanged. Both formats.
#[test]
fn one_bad_cell_anywhere_issues_and_empties_only_it() {
    let colours = strings(&["red", "blue"]);
    let alphabet = strings(&["*", "#"]);
    let mut rng = Rng(0x2026_1219_0005);
    for case in 0..500 {
        let width = 1 + rng.below(6);
        let height = 1 + rng.below(6);
        let bad_x = rng.below(width);
        let bad_y = rng.below(height);
        // Word format.
        let clean_lines: Vec<String> = (0..height)
            .map(|_| vec!["red=*"; width].join(","))
            .collect();
        let (base, issues) =
            parse_answer_lines(&clean_lines, width, height, Some(&alphabet), &colours);
        assert!(issues.is_empty(), "case {case}");
        for bad in ["pink=*", "red=@", "bogus"] {
            let mut lines = clean_lines.clone();
            let mut cells: Vec<&str> = lines[bad_y].split(',').collect();
            cells[bad_x] = bad;
            lines[bad_y] = cells.join(",");
            let (drawing, issues) =
                parse_answer_lines(&lines, width, height, Some(&alphabet), &colours);
            assert_eq!(issues.len(), 1, "case {case} bad {bad}: {issues:?}");
            assert_eq!(drawing.cells[bad_y][bad_x], None, "case {case} bad {bad}");
            for y in 0..height {
                for x in 0..width {
                    if (x, y) != (bad_x, bad_y) {
                        assert_eq!(drawing.cells[y][x], base.cells[y][x], "case {case}");
                    }
                }
            }
        }
        // Symbol format.
        let clean_lines: Vec<String> = (0..height).map(|_| "R*".repeat(width)).collect();
        let (base, issues) =
            parse_symbol_lines(&clean_lines, width, height, &colours, Some(&alphabet));
        assert!(issues.is_empty(), "case {case}");
        for bad in ["P*", "R@", "Z*"] {
            let mut lines = clean_lines.clone();
            let mut chars: Vec<char> = lines[bad_y].chars().collect();
            let bad_chars: Vec<char> = bad.chars().collect();
            chars[2 * bad_x] = bad_chars[0];
            chars[2 * bad_x + 1] = bad_chars[1];
            lines[bad_y] = chars.into_iter().collect();
            let (drawing, issues) =
                parse_symbol_lines(&lines, width, height, &colours, Some(&alphabet));
            assert_eq!(issues.len(), 1, "case {case} bad {bad}: {issues:?}");
            assert_eq!(drawing.cells[bad_y][bad_x], None, "case {case} bad {bad}");
            for y in 0..height {
                for x in 0..width {
                    if (x, y) != (bad_x, bad_y) {
                        assert_eq!(drawing.cells[y][x], base.cells[y][x], "case {case}");
                    }
                }
            }
        }
    }
}

/// Mirrors `issue_free_does_not_imply_ideal` (g): a perfectly
/// formed answer can be perfectly wrong; and its converse
/// separation — content equal to the ideal with issues present.
#[test]
fn issue_free_is_not_correct_and_content_equal_is_not_form_clean() {
    let colours = strings(&["red", "blue"]);
    let alphabet = strings(&["*"]);
    let ideal = Drawing::from_cells(1, 1, [Block::new(0, 0, "red", "*")]);
    let (drawing, issues) = parse_answer_text("blue=*", 1, 1, Some(&alphabet), &colours);
    assert!(issues.is_empty(), "{issues:?}");
    assert_ne!(drawing, ideal);
    let (drawing, issues) = parse_symbol_answer("R*.", 1, 1, &colours, Some(&alphabet));
    assert_eq!(drawing, ideal);
    assert!(!issues.is_empty());
}

/// The string mechanics the Lean model takes as boundary,
/// pinned on the real code: cell trim (but no trim inside the
/// pair), first-`=` split, CRLF line splitting, no trim in
/// symbol format, Unicode symbols.
#[test]
fn string_mechanics_boundary_pinned() {
    let colours = strings(&["red", "blue"]);
    let alphabet = strings(&["*", "#"]);
    // Trim around cells is content-fine but form-reported
    // (fairness form defect, 2026-12-30).
    let (drawing, issues) = parse_answer_text(" red=* , . ", 2, 1, Some(&alphabet), &colours);
    assert!(
        issues.iter().all(|i| i.starts_with("form-only:")),
        "{issues:?}"
    );
    assert!(drawing.cells[0][0].is_some());
    // Spaces around '=' are a declared form-only defect: the
    // content cell is recovered, never silently form-clean.
    let (drawing, issues) = parse_answer_text("red =*", 1, 1, Some(&alphabet), &colours);
    assert!(
        issues.iter().all(|i| i.starts_with("form-only:")),
        "{issues:?}"
    );
    assert_eq!(drawing.cells[0][0], Some(Block::new(0, 0, "red", "*")));
    // First '=' splits: symbol is "*." — rejected constrained,
    // a valid token unconstrained (accepted as that symbol).
    let (drawing, issues) = parse_answer_text("red=*.", 1, 1, Some(&alphabet), &colours);
    assert!(!issues.is_empty());
    assert_eq!(drawing.cells[0][0], None);
    let (drawing, issues) = parse_answer_text("red=*.", 1, 1, None, &colours);
    assert!(issues.is_empty(), "{issues:?}");
    assert_eq!(drawing.cells[0][0].as_ref().unwrap().symbol, "*.");
    // CRLF and a trailing newline split as Python splitlines.
    let (drawing, issues) =
        parse_answer_text("red=*,.\r\n.,blue=#\r\n", 2, 2, Some(&alphabet), &colours);
    assert!(issues.is_empty(), "{issues:?}");
    assert_eq!(drawing.cells[1][1].as_ref().unwrap().color, "blue");
    // Symbol format does not trim: spaces are chars, counted.
    let (_, issues) = parse_symbol_answer(" R* ", 1, 1, &colours, Some(&alphabet));
    assert!(!issues.is_empty());
    // Unicode symbol: one char in symbol format, a token in word.
    let (drawing, issues) = parse_symbol_answer("R🙂", 1, 1, &colours, None);
    assert!(issues.is_empty(), "{issues:?}");
    assert_eq!(drawing.cells[0][0].as_ref().unwrap().symbol, "🙂");
    let (drawing, issues) = parse_answer_text("red=🙂", 1, 1, None, &colours);
    assert!(issues.is_empty(), "{issues:?}");
    assert_eq!(drawing.cells[0][0].as_ref().unwrap().symbol, "🙂");
}

/// The round-trip tests above format through the same
/// `COLOR_CODES_FALLBACK` table the parser reads, so a swapped
/// pair in the table (R<->B) would round-trip cleanly and no
/// test would notice. Pin the table literally, pin each code
/// letter parsing to its named colour, and pin the exact
/// word-format rendering of a known drawing (a co-mutation of
/// formatter+parser cannot pass these).
#[test]
fn colour_code_table_and_word_format_pinned_exactly() {
    assert_eq!(
        COLOR_CODES_FALLBACK,
        [
            ("red", "R"),
            ("blue", "B"),
            ("green", "G"),
            ("yellow", "Y"),
            ("orange", "O"),
            ("purple", "P"),
            ("black", "X"),
            ("white", "W"),
        ]
    );
    let all_colours: Vec<String> = COLOR_CODES_FALLBACK
        .iter()
        .map(|(colour, _)| colour.to_string())
        .collect();
    for (colour, code) in COLOR_CODES_FALLBACK {
        let (drawing, issues) = parse_symbol_answer(&format!("{code}*"), 1, 1, &all_colours, None);
        assert!(issues.is_empty(), "{code}: {issues:?}");
        let block = drawing.cells[0][0].as_ref().unwrap();
        assert_eq!(block.color, colour, "code {code}");
        assert_eq!(block.symbol, "*");
    }
    // A code letter whose colour is not in the task palette is
    // rejected, even though the letter is in the table.
    let (drawing, issues) = parse_symbol_answer("G*", 1, 1, &strings(&["red", "blue"]), None);
    assert!(!issues.is_empty());
    assert_eq!(drawing.cells[0][0], None);

    let drawing = Drawing::from_cells(
        3,
        2,
        [
            Block::new(0, 0, "red", "*"),
            Block::new(2, 0, "blue", "#"),
            Block::new(1, 1, "green", "+"),
        ],
    );
    assert_eq!(
        format_drawing(&drawing),
        strings(&["red=*,.,blue=#", ".,green=+,."])
    );
}
