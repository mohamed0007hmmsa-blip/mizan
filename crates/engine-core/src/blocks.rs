//! Blocks: the unit of every drawing. Faithful port of
//! `engine/blocks.py`.
//!
//! A block is one cell of the grid, carrying BOTH attributes, and
//! both are content: `color` (e.g. `"red"`) and `symbol` (one
//! writable unit, e.g. `"="`, `"*"`, `"A"`, or an emoji token). A
//! symbol is one token: a non-empty string with no whitespace and
//! none of the canonical-text delimiters (`| ; : , =`), so a
//! canonical description can be parsed back exactly.
//!
//! Positions are planned in blocks along X (column, left to right)
//! and Y (row, top to bottom), both 0-based. A [`Drawing`] is a
//! rectangular grid of cells, each empty or holding one [`Block`].

use crate::{json_str, py_repr_str};

/// Colour names a block may carry. The palette is a default only;
/// any token passing [`is_valid_token`] is a usable colour.
pub const COLORS: [&str; 8] = [
    "red", "blue", "green", "yellow", "orange", "purple", "black", "white",
];

/// Symbol tokens a block may carry (default palette only).
pub const SYMBOLS: [&str; 8] = ["-", "*", "#", "+", "o", "/", "@", "~"];

/// Letters are symbols too: the alphabet is general -- blocks,
/// symbols, letters, any writable input, emojis.
pub const LETTERS: [&str; 26] = [
    "A", "B", "C", "D", "E", "F", "G", "H", "I", "J", "K", "L", "M", "N", "O", "P", "Q", "R", "S",
    "T", "U", "V", "W", "X", "Y", "Z",
];

/// Characters that may not appear inside a colour or symbol token,
/// because the canonical text format uses them as delimiters.
/// (Python `_FORBIDDEN_IN_TOKEN`: space, tab, newline, carriage
/// return, `|`, `;`, `:`, `,`, `=`.)
const FORBIDDEN_IN_TOKEN: &[char] = &[' ', '\t', '\n', '\r', '|', ';', ':', ',', '='];

/// True iff `token` is one usable alphabet unit: a non-empty string
/// with no whitespace (of the forbidden set above) and no
/// canonical-text delimiter. Matches Python `is_valid_token`
/// exactly, including that other Unicode whitespace is allowed.
pub fn is_valid_token(token: &str) -> bool {
    !token.is_empty() && !token.chars().any(|ch| FORBIDDEN_IN_TOKEN.contains(&ch))
}

/// Largest grid (in cells) the allocating constructors
/// ([`Drawing::try_empty`], [`Drawing::try_from_cells`]) will
/// materialise. Matches the bound the uniqueness/generation
/// gates already refuse above; valid tasks are far below it.
/// A hand-built [`Drawing`] literal or [`Drawing::try_new`] over
/// caller-allocated cells is not capped: that memory already
/// exists, so refusing it would only break valid drawings.
pub const MAX_DRAWING_CELLS: usize = 16_777_216;

/// The four side-sharing neighbours of cell `(x, y)`, in Python's
/// order. "Next to" means sharing a side, never diagonal.
/// Saturating at the `i64` extremes (a neighbour coordinate
/// beyond `i64` cannot be represented; saturation keeps the
/// result on the same side instead of overflowing/wrapping).
pub fn neighbours4(x: i64, y: i64) -> [(i64, i64); 4] {
    [
        (x.saturating_add(1), y),
        (x.saturating_sub(1), y),
        (x, y.saturating_add(1)),
        (x, y.saturating_sub(1)),
    ]
}

/// One cell of the grid, at block coordinates `(x, y)`, carrying a
/// colour AND a symbol.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Block {
    /// X coordinate.
    pub x: usize,
    /// Y coordinate.
    pub y: usize,
    /// Colour name.
    pub color: String,
    /// Drawing symbol.
    pub symbol: String,
}

impl Block {
    /// Checked constructor: Python `Block(...)` raising `ValueError`
    /// becomes `Err` with the same message.
    pub fn try_new(
        x: usize,
        y: usize,
        color: impl Into<String>,
        symbol: impl Into<String>,
    ) -> Result<Block, String> {
        let color = color.into();
        let symbol = symbol.into();
        if !is_valid_token(&color) {
            return Err(format!("invalid colour token {}", py_repr_str(&color)));
        }
        if !is_valid_token(&symbol) {
            return Err(format!("invalid symbol token {}", py_repr_str(&symbol)));
        }
        Ok(Block {
            x,
            y,
            color,
            symbol,
        })
    }

    /// Python `Block(...)`: panics (Python raises) on invalid tokens.
    pub fn new(x: usize, y: usize, color: impl Into<String>, symbol: impl Into<String>) -> Block {
        Self::try_new(x, y, color, symbol).unwrap_or_else(|e| panic!("{e}"))
    }

    /// Position of the value, if present.
    pub fn position(&self) -> (usize, usize) {
        (self.x, self.y)
    }

    /// Canonical identity of this block, for exact comparison.
    pub fn key(&self) -> (usize, usize, &str, &str) {
        (self.x, self.y, &self.color, &self.symbol)
    }

    /// Python `to_dict()` as a JSON string, same keys, same order.
    pub fn to_json(&self) -> String {
        format!(
            "{{\"x\": {}, \"y\": {}, \"color\": {}, \"symbol\": {}}}",
            self.x,
            self.y,
            json_str(&self.color),
            json_str(&self.symbol)
        )
    }
}

/// Zero/huge dimension gate for code about to allocate a
/// `width` x `height` grid, with the same messages
/// [`Drawing::try_new`] uses for zero. Callers that allocate a
/// grid from untrusted dimensions (answer parsers, audit
/// baselines) must run this BEFORE allocating: above
/// [`MAX_DRAWING_CELLS`] the allocation itself is the failure
/// (capacity-overflow panic / OOM kill), so the bound the rest
/// of the engine already refuses above is decided here first.
pub fn check_allocatable(width: usize, height: usize) -> Result<(), String> {
    if width == 0 {
        return Err(format!("width must be a positive integer, got {width}"));
    }
    if height == 0 {
        return Err(format!("height must be a positive integer, got {height}"));
    }
    match width.checked_mul(height) {
        Some(cells) if cells <= MAX_DRAWING_CELLS => Ok(()),
        _ => Err(format!(
            "drawing {width}x{height} exceeds {MAX_DRAWING_CELLS} cells"
        )),
    }
}

/// A rectangular grid of blocks. `cells` is rows (`y`) of columns
/// (`x`); an entry is a [`Block`] or `None` (empty cell). Every
/// block in the grid must sit at its own `(x, y)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Drawing {
    /// Grid width in cells.
    pub width: usize,
    /// Grid height in cells.
    pub height: usize,
    /// Cells.
    pub cells: Vec<Vec<Option<Block>>>,
}

impl Drawing {
    /// Checked constructor mirroring Python `Drawing(...)` validation.
    pub fn try_new(
        width: usize,
        height: usize,
        cells: Vec<Vec<Option<Block>>>,
    ) -> Result<Drawing, String> {
        if width == 0 {
            return Err(format!("width must be a positive integer, got {width}"));
        }
        if height == 0 {
            return Err(format!("height must be a positive integer, got {height}"));
        }
        if cells.len() != height {
            return Err(format!("drawing needs {height} rows, got {}", cells.len()));
        }
        for (y, row) in cells.iter().enumerate() {
            if row.len() != width {
                return Err(format!("row {y} needs {width} cells, got {}", row.len()));
            }
            for (x, block) in row.iter().enumerate() {
                if let Some(block) = block {
                    if (block.x, block.y) != (x, y) {
                        return Err(format!(
                            "block at ({x}, {y}) reports position ({}, {})",
                            block.x, block.y
                        ));
                    }
                    // Token validity is deliberately NOT checked
                    // here: `Block` fields are public, and a
                    // hand-built drawing carrying a corrupt
                    // colour/symbol (empty, whitespace, delimiter)
                    // is scored downstream as form + content
                    // errors (engine-complexity pins this), so
                    // construction must not panic on it. The
                    // checked gate is `Block::try_new`; rendering
                    // a corrupt drawing yields ambiguous canonical
                    // text, which parsers reject cell by cell.
                }
            }
        }
        Ok(Drawing {
            width,
            height,
            cells,
        })
    }

    /// Python `Drawing(...)`: panics (Python raises) when invalid.
    pub fn new(width: usize, height: usize, cells: Vec<Vec<Option<Block>>>) -> Drawing {
        Self::try_new(width, height, cells).unwrap_or_else(|e| panic!("{e}"))
    }

    /// Checked [`Drawing::empty`]: zero dimensions and grids
    /// above [`MAX_DRAWING_CELLS`] are a clean `Err`, decided
    /// before any allocation (never an OOM/capacity panic).
    pub fn try_empty(width: usize, height: usize) -> Result<Drawing, String> {
        check_allocatable(width, height)?;
        Ok(Drawing {
            width,
            height,
            cells: vec![vec![None; width]; height],
        })
    }

    /// An all-empty grid of the given size. Panics on zero or
    /// over-[`MAX_DRAWING_CELLS`] dimensions (the signature has
    /// no error channel; use [`Drawing::try_empty`] to handle
    /// untrusted sizes).
    pub fn empty(width: usize, height: usize) -> Drawing {
        Self::try_empty(width, height).unwrap_or_else(|e| panic!("{e}"))
    }

    /// Build a drawing from the filled blocks; every other cell is
    /// empty. Errors (Python raises) on a block outside the grid or
    /// on two blocks in one cell.
    pub fn try_from_cells(
        width: usize,
        height: usize,
        filled: impl IntoIterator<Item = Block>,
    ) -> Result<Drawing, String> {
        // Validate before allocating: a checked constructor must
        // return Err on zero/huge dimensions, not panic or OOM
        // inside `vec![vec![None; width]; height]`.
        check_allocatable(width, height)?;
        let mut grid: Vec<Vec<Option<Block>>> = vec![vec![None; width]; height];
        for block in filled {
            if block.x >= width || block.y >= height {
                return Err(format!(
                    "block Block(x={}, y={}, color={}, symbol={}) is outside the grid",
                    block.x,
                    block.y,
                    py_repr_str(&block.color),
                    py_repr_str(&block.symbol)
                ));
            }
            if grid[block.y][block.x].is_some() {
                return Err(format!("two blocks at ({}, {})", block.x, block.y));
            }
            let (x, y) = (block.x, block.y);
            grid[y][x] = Some(block);
        }
        Drawing::try_new(width, height, grid)
    }

    /// Python `Drawing.from_cells(...)`: panics when invalid.
    pub fn from_cells(
        width: usize,
        height: usize,
        filled: impl IntoIterator<Item = Block>,
    ) -> Drawing {
        Self::try_from_cells(width, height, filled).unwrap_or_else(|e| panic!("{e}"))
    }

    /// Checked [`Drawing::at`]: outside the grid (including a
    /// hand-built drawing whose `cells` shape disagrees with
    /// `width`/`height`) is a clean `Err`, never a panic.
    pub fn try_at(&self, x: usize, y: usize) -> Result<Option<&Block>, String> {
        // `get`, not indexing: a hand-constructed drawing whose
        // `cells` shape disagrees with `width`/`height` (public
        // fields) errors with the documented message, not an
        // index-out-of-bounds inside the grid.
        match self.cells.get(y).and_then(|row| row.get(x)) {
            Some(cell) if x < self.width && y < self.height => Ok(cell.as_ref()),
            _ => Err(format!("cell ({x}, {y}) is outside the grid")),
        }
    }

    /// The block at `(x, y)`, or `None` if that cell is empty.
    /// Panics outside the grid (Python raises `ValueError`);
    /// use [`Drawing::try_at`] for untrusted coordinates.
    pub fn at(&self, x: usize, y: usize) -> Option<&Block> {
        self.try_at(x, y).unwrap_or_else(|e| panic!("{e}"))
    }

    /// All filled blocks, in row-major order (y, then x).
    /// Stored cells are counted verbatim, even in a hand-built
    /// drawing whose `cells` shape disagrees with
    /// `width`/`height`: corrupt extra blocks are evidence a
    /// scorer must charge for, never silently hidden here.
    pub fn filled_cells(&self) -> Vec<&Block> {
        self.cells
            .iter()
            .flat_map(|row| row.iter())
            .filter_map(|cell| cell.as_ref())
            .collect()
    }

    /// Filled-cell count.
    pub fn n_filled(&self) -> usize {
        self.cells
            .iter()
            .map(|row| row.iter().filter(|cell| cell.is_some()).count())
            .sum()
    }

    /// Cell counts by colour. Scans the grid directly:
    /// materialising `filled_cells()` (a Vec of references) to
    /// count one value allocated per call on hot paths
    /// (private-rule pinning counts every symbol).
    pub fn count_by_color(&self, color: &str) -> usize {
        self.cells
            .iter()
            .flat_map(|row| row.iter())
            .filter(|cell| cell.as_ref().is_some_and(|b| b.color == color))
            .count()
    }

    /// Cell counts by symbol (see [`Drawing::count_by_color`]).
    pub fn count_by_symbol(&self, symbol: &str) -> usize {
        self.cells
            .iter()
            .flat_map(|row| row.iter())
            .filter(|cell| cell.as_ref().is_some_and(|b| b.symbol == symbol))
            .count()
    }

    /// Colours used, sorted. Only distinct values are cloned
    /// (previously every filled cell's colour was cloned, then
    /// sorted and deduped).
    pub fn colors_used(&self) -> Vec<String> {
        self.cells
            .iter()
            .flat_map(|row| row.iter())
            .filter_map(|cell| cell.as_ref().map(|b| b.color.as_str()))
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .map(str::to_string)
            .collect()
    }

    /// Symbols used, sorted (see [`Drawing::colors_used`]).
    pub fn symbols_used(&self) -> Vec<String> {
        self.cells
            .iter()
            .flat_map(|row| row.iter())
            .filter_map(|cell| cell.as_ref().map(|b| b.symbol.as_str()))
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .map(str::to_string)
            .collect()
    }

    /// True iff the drawing mirrors itself across `axis`:
    /// `"vertical"` (left-right mirror, x -> width-1-x),
    /// `"horizontal"` (top-bottom mirror, y -> height-1-y), or
    /// `"both"`. Mirroring forces filled-ness too: the mirror of a
    /// filled cell must be filled with the same block, and the
    /// mirror of an empty cell must be empty. An unknown axis is
    /// `false` (fail-closed: symmetry under an axis the engine
    /// does not define is never claimed; Python raises, but a
    /// boolean has a safe value here and corrupt rule params
    /// reach this through the checkers). A hand-constructed
    /// drawing whose `cells` shape disagrees with
    /// `width`/`height`, or whose blocks do not sit at their own
    /// `(x, y)`, is likewise `false`, never vacuously symmetric.
    /// A zero-dimension hand-built drawing is `false` too: no
    /// cells is no evidence of symmetry (the checked
    /// constructors refuse zero dimensions, so no valid drawing
    /// is affected; an all-empty drawing of positive size stays
    /// symmetric, which is mathematical truth).
    pub fn is_symmetric(&self, axis: &str) -> bool {
        if self.width == 0 || self.height == 0 {
            return false;
        }
        match axis {
            "vertical" | "horizontal" => {}
            "both" => {
                return self.is_symmetric("vertical") && self.is_symmetric("horizontal");
            }
            _ => return false,
        }
        if self.cells.len() != self.height || self.cells.iter().any(|row| row.len() != self.width) {
            return false;
        }
        for (y, row) in self.cells.iter().enumerate() {
            for (x, cell) in row.iter().enumerate() {
                let Some(block) = cell else { continue };
                if (block.x, block.y) != (x, y) {
                    return false;
                }
                let (mx, my) = if axis == "vertical" {
                    (self.width - 1 - x, y)
                } else {
                    (x, self.height - 1 - y)
                };
                match self.cells.get(my).and_then(|r| r.get(mx)) {
                    Some(Some(other)) => {
                        if (other.color.as_str(), other.symbol.as_str())
                            != (block.color.as_str(), block.symbol.as_str())
                        {
                            return false;
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    /// One string per row, in the canonical row format: cells
    /// comma-joined, each filled cell as `color=symbol` and `.` for
    /// an empty cell. Lossless -- both attributes of every block
    /// are content, so both are shown.
    pub fn rows_as_text(&self) -> Vec<String> {
        self.cells
            .iter()
            .map(|row| {
                row.iter()
                    .map(|cell| match cell {
                        Some(block) => {
                            format!("{}={}", block.color, block.symbol)
                        }
                        None => ".".to_string(),
                    })
                    .collect::<Vec<_>>()
                    .join(",")
            })
            .collect()
    }

    /// Python `to_dict()` as a JSON string, same keys, same order.
    pub fn to_json(&self) -> String {
        let cells: Vec<String> = self.filled_cells().iter().map(|b| b.to_json()).collect();
        format!(
            "{{\"width\": {}, \"height\": {}, \"cells\": [{}]}}",
            self.width,
            self.height,
            cells.join(", ")
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tokens() {
        assert!(is_valid_token("red"));
        assert!(is_valid_token("*"));
        assert!(is_valid_token("🙂"));
        for bad in ["", "a b", "a\tb", "a|b", "a;b", "a:b", "a,b", "a=b", "a\nb"] {
            assert!(!is_valid_token(bad), "{bad:?}");
        }
        assert_eq!(COLORS.len(), 8);
        assert_eq!(SYMBOLS, ["-", "*", "#", "+", "o", "/", "@", "~"]);
        assert_eq!(LETTERS[0], "A");
        assert_eq!(LETTERS[25], "Z");
        assert_eq!(neighbours4(1, 2), [(2, 2), (0, 2), (1, 3), (1, 1)]);
    }

    #[test]
    fn block_and_drawing() {
        assert!(Block::try_new(0, 0, "red", "=").is_err()); // '=' forbidden
        let d = Drawing::from_cells(
            3,
            2,
            [
                Block::new(0, 0, "red", "*"),
                Block::new(2, 0, "red", "*"),
                Block::new(1, 1, "blue", "#"),
            ],
        );
        assert_eq!(d.n_filled(), 3);
        assert_eq!(d.count_by_color("red"), 2);
        assert_eq!(d.count_by_symbol("#"), 1);
        assert_eq!(d.colors_used(), ["blue", "red"]);
        assert_eq!(d.symbols_used(), ["#", "*"]);
        assert_eq!(d.rows_as_text(), ["red=*,.,red=*", ".,blue=#,."]);
        assert!(d.is_symmetric("vertical"));
        assert!(!d.is_symmetric("horizontal"));
        assert!(!d.is_symmetric("both"));
        assert!(d.at(1, 0).is_none());
        assert_eq!(d.at(0, 0).unwrap().key(), (0, 0, "red", "*"));
        assert!(Drawing::try_from_cells(
            2,
            2,
            [Block::new(0, 0, "red", "*"), Block::new(0, 0, "blue", "#")]
        )
        .is_err());
        assert!(Drawing::try_from_cells(2, 2, [Block::new(5, 0, "red", "*")]).is_err());
        assert_eq!(Drawing::empty(2, 1).rows_as_text(), [".,.".to_string()]);
        assert_eq!(
            d.to_json(),
            "{\"width\": 3, \"height\": 2, \"cells\": [{\"x\": 0, \"y\": 0, \"color\": \"red\", \"symbol\": \"*\"}, {\"x\": 2, \"y\": 0, \"color\": \"red\", \"symbol\": \"*\"}, {\"x\": 1, \"y\": 1, \"color\": \"blue\", \"symbol\": \"#\"}]}"
        );
    }

    #[test]
    fn corrupt_block_tokens_clean_at_checked_gate_permissive_in_drawing() {
        // `Block::try_new` is the checked gate: empty,
        // whitespace, and delimiter colour/symbol are clean
        // errors there.
        for (color, symbol) in [
            ("", "*"),
            (" ", "*"),
            ("a b", "*"),
            ("a=b", "c"),
            ("red", ""),
            ("red", " "),
            ("red", "a,b"),
            ("red", "a b"),
            ("red", "a|b"),
            ("red", "\t"),
        ] {
            assert!(
                Block::try_new(0, 0, color, symbol).is_err(),
                "{color:?}/{symbol:?}"
            );
            // Struct literals bypass that gate (public fields);
            // drawing construction stays permissive by design
            // so scorers can charge form + content for a
            // corrupt-token drawing instead of panicking
            // (pinned by engine-complexity). Rendering is
            // verbatim; parsers reject such cells.
            let bad = Block {
                x: 0,
                y: 0,
                color: color.into(),
                symbol: symbol.into(),
            };
            let d = Drawing::try_new(1, 1, vec![vec![Some(bad.clone())]]).unwrap();
            assert_eq!(d.rows_as_text(), [format!("{color}={symbol}")]);
            assert!(Drawing::try_from_cells(1, 1, [bad]).is_ok());
        }
        // Multi-char tokens are valid by design (colour names,
        // internal tokens such as "comma", emoji).
        let ok = Drawing::try_from_cells(
            2,
            1,
            [
                Block::new(0, 0, "crimson", "comma"),
                Block::new(1, 0, "red", "🙂"),
            ],
        )
        .unwrap();
        assert_eq!(ok.rows_as_text(), ["crimson=comma,red=🙂"]);
        // Zero dimensions are a clean Err, not a panic, on the
        // checked constructors.
        assert!(Drawing::try_new(0, 1, vec![]).is_err());
        assert!(Drawing::try_new(1, 0, vec![]).is_err());
        assert!(Drawing::try_from_cells(0, 1, []).is_err());
    }

    #[test]
    fn inconsistent_hand_built_drawing_does_not_panic() {
        // `cells` shape disagreeing with width/height, and a
        // block outside the declared width: not symmetric, no
        // underflow/index panic.
        let short = Drawing {
            width: 3,
            height: 2,
            cells: vec![vec![Some(Block::new(0, 0, "red", "*"))]],
        };
        assert!(!short.is_symmetric("vertical"));
        assert!(!short.is_symmetric("horizontal"));
        let outside = Drawing {
            width: 1,
            height: 1,
            cells: vec![vec![None, Some(Block::new(1, 0, "red", "*"))]],
        };
        assert!(!outside.is_symmetric("vertical"));
        let zero = Drawing {
            width: 0,
            height: 0,
            cells: vec![],
        };
        // Zero dimensions: no evidence, never vacuously
        // symmetric (was `true` before the 2026-12-20
        // blocks/drawing audit).
        assert!(!zero.is_symmetric("vertical"));
        assert!(!zero.is_symmetric("both"));
        let zero_w = Drawing {
            width: 0,
            height: 2,
            cells: vec![vec![], vec![]],
        };
        assert!(!zero_w.is_symmetric("both"));
        let zero_h = Drawing {
            width: 3,
            height: 0,
            cells: vec![],
        };
        assert!(!zero_h.is_symmetric("horizontal"));
        assert_eq!(zero.n_filled(), 0);
        assert!(zero.rows_as_text().is_empty());
    }

    #[test]
    fn adversarial_dimensions_and_symmetry() {
        // Saturating neighbours at the i64 extremes (was an
        // overflow panic in debug / wrap in release).
        assert_eq!(
            neighbours4(i64::MAX, i64::MIN),
            [
                (i64::MAX, i64::MIN),
                (i64::MAX - 1, i64::MIN),
                (i64::MAX, i64::MIN + 1),
                (i64::MAX, i64::MIN),
            ]
        );
        // Checked allocating constructors: clean Err, decided
        // before allocation, on zero and huge dimensions.
        for (w, h) in [
            (0, 1),
            (1, 0),
            (usize::MAX / 2, 1),
            (1, usize::MAX / 2),
            (20_000, 1_000), // 20M cells > MAX_DRAWING_CELLS
            (MAX_DRAWING_CELLS + 1, 1),
        ] {
            assert!(Drawing::try_empty(w, h).is_err(), "try_empty {w}x{h}");
            assert!(
                Drawing::try_from_cells(w, h, []).is_err(),
                "try_from_cells {w}x{h}"
            );
        }
        assert!(Drawing::try_empty(1, 1).is_ok());
        // Symmetry: unknown axis and corrupt hand-built shapes
        // are false, never a panic or a vacuous pass.
        assert!(!Drawing::empty(2, 2).is_symmetric("diagonal"));
        assert!(!Drawing::empty(2, 2).is_symmetric(""));
        let wrong_pos = Drawing {
            width: 2,
            height: 1,
            cells: vec![vec![Some(Block::new(1, 0, "red", "*")), None]],
        };
        assert!(!wrong_pos.is_symmetric("vertical"));
        let extra_row = Drawing {
            width: 1,
            height: 1,
            cells: vec![vec![Some(Block::new(0, 0, "red", "*"))], vec![]],
        };
        assert!(!extra_row.is_symmetric("vertical"));
        assert!(!extra_row.is_symmetric("both"));
        // An all-empty valid drawing is symmetric (mathematical
        // truth, not a certificate: uniqueness gates reject
        // empty ideals separately).
        assert!(Drawing::empty(2, 2).is_symmetric("both"));
    }

    #[test]
    #[should_panic(expected = "cell (2, 0) is outside the grid")]
    fn at_inconsistent_drawing_panics_with_documented_message() {
        let short = Drawing {
            width: 3,
            height: 1,
            cells: vec![vec![None]],
        };
        let _ = short.at(2, 0);
    }

    #[test]
    fn try_at_checked_twin() {
        let short = Drawing {
            width: 3,
            height: 1,
            cells: vec![vec![None]],
        };
        assert_eq!(short.try_at(0, 0), Ok(None));
        assert_eq!(
            short.try_at(2, 0),
            Err("cell (2, 0) is outside the grid".to_string())
        );
        assert!(Drawing::empty(2, 2).try_at(5, 0).is_err());
    }
}
