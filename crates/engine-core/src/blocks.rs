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

/// The four side-sharing neighbours of cell `(x, y)`, in Python's
/// order. "Next to" means sharing a side, never diagonal.
pub fn neighbours4(x: i64, y: i64) -> [(i64, i64); 4] {
    [(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)]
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

    /// An all-empty grid of the given size.
    pub fn empty(width: usize, height: usize) -> Drawing {
        Drawing::new(width, height, vec![vec![None; width]; height])
    }

    /// Build a drawing from the filled blocks; every other cell is
    /// empty. Errors (Python raises) on a block outside the grid or
    /// on two blocks in one cell.
    pub fn try_from_cells(
        width: usize,
        height: usize,
        filled: impl IntoIterator<Item = Block>,
    ) -> Result<Drawing, String> {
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

    /// The block at `(x, y)`, or `None` if that cell is empty.
    /// Panics outside the grid (Python raises `ValueError`).
    pub fn at(&self, x: usize, y: usize) -> Option<&Block> {
        if x >= self.width || y >= self.height {
            panic!("cell ({x}, {y}) is outside the grid");
        }
        self.cells[y][x].as_ref()
    }

    /// All filled blocks, in row-major order (y, then x).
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
            .flat_map(|row| row.iter())
            .filter(|cell| cell.is_some())
            .count()
    }

    /// Cell counts by colour.
    pub fn count_by_color(&self, color: &str) -> usize {
        self.filled_cells()
            .iter()
            .filter(|b| b.color == color)
            .count()
    }

    /// Cell counts by symbol.
    pub fn count_by_symbol(&self, symbol: &str) -> usize {
        self.filled_cells()
            .iter()
            .filter(|b| b.symbol == symbol)
            .count()
    }

    /// Colours used.
    pub fn colors_used(&self) -> Vec<String> {
        let mut used: Vec<String> = self
            .filled_cells()
            .iter()
            .map(|b| b.color.clone())
            .collect();
        used.sort();
        used.dedup();
        used
    }

    /// Symbols used.
    pub fn symbols_used(&self) -> Vec<String> {
        let mut used: Vec<String> = self
            .filled_cells()
            .iter()
            .map(|b| b.symbol.clone())
            .collect();
        used.sort();
        used.dedup();
        used
    }

    /// True iff the drawing mirrors itself across `axis`:
    /// `"vertical"` (left-right mirror, x -> width-1-x),
    /// `"horizontal"` (top-bottom mirror, y -> height-1-y), or
    /// `"both"`. Mirroring forces filled-ness too: the mirror of a
    /// filled cell must be filled with the same block, and the
    /// mirror of an empty cell must be empty. Panics on an unknown
    /// axis (Python raises `ValueError`).
    pub fn is_symmetric(&self, axis: &str) -> bool {
        match axis {
            "vertical" | "horizontal" => {}
            "both" => {
                return self.is_symmetric("vertical") && self.is_symmetric("horizontal");
            }
            other => panic!("unknown symmetry axis {}", py_repr_str(other)),
        }
        for block in self.filled_cells() {
            let (mx, my) = if axis == "vertical" {
                (self.width - 1 - block.x, block.y)
            } else {
                (block.x, self.height - 1 - block.y)
            };
            match &self.cells[my][mx] {
                None => return false,
                Some(other) => {
                    if (other.color.as_str(), other.symbol.as_str())
                        != (block.color.as_str(), block.symbol.as_str())
                    {
                        return false;
                    }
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
}
