"""Orthogonal parameter axes for drawing tasks (Mohamed, 2026-12-18).

Generalisation, as concepts (examples are not literal specs): a
task is a point in a product of INDEPENDENT axes, and the engine
chooses the point randomly per seed --

  1. language/script   Arabic, Latin basic (upper+lower), German
                       (Latin + A-umlaut/O-umlaut/U-umlaut/ae/oe/ue/
                       sharp-s), digits, punctuation; extensible
                       registry; several scripts mixed in one grid.
  2. drawing alphabet  arbitrary symbol sets: one symbol; two
                       symbols (body/dot ink classes, checker
                       pattern, or fg/bg where empty cells carry
                       the background symbol); symbol+letter
                       mixtures alternating by a stated rule.
  3. scale             non-uniform: scale_x != scale_y widens or
                       narrows glyphs; exact forced grid sizes;
                       rendering NEVER clips (raises instead).
  4. layout            segments in a row or a column.
  5. meeting relations answer between two specified symbols that
                       touch it (flanking columns/rows adjacent to
                       the answer bounding box), a letter beside a
                       symbol, part A touching part B, a part
                       inside a frame.  Every relation is a
                       machine-checkable predicate on a plain grid
                       and is stated in the prompt.
  6. content           the words/numbers drawn, per script.

Construction is witness-first like ``engine.semantic``: segments
compose through the canonical glyph tables into the ideal, so the
ideal is correct by construction.  Uniqueness: engine-private
rules (exclusion cover of empty cells + exact counts + position
pinning of every non-majority symbol) pin the ideal cell for
cell; ``propagate.prove_unique`` certifies per task and
``unique=True`` only when certification actually ran and passed.
The public prompt states the question (segments, axes, relations,
bounding box, filled count) -- never the bitmap.  Public
conditions alone do not pin the drawing (same caveat as
semantic.py); the private rules are never shown.

Scoring: joint binary verdict via ``engine.verify`` plus
per-axis diagnostics (content per segment, alphabet symbol
assignment, scale/layout bounding box, each relation checker).

Parameter space: ``parameter_space_size`` counts the bounded
generator's parameter tuples combinatorially (product of axis
options, with a conservative lower bound over the fully
independent subset).  The API itself is unbounded in scale and
content length, so the task family is infinite -- formalised in
``lean/AxesCardinality.lean``, which also refutes infinitude for
fixed finite axes with everything bounded.
"""

from __future__ import annotations

import random
import time
from dataclasses import dataclass, field
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

from .blocks import COLORS, Block, Drawing, is_valid_token
from .program import Rule, Task, rule_params
from .propagate import prove_unique
from .semantic import ARABIC_GLYPHS, GLYPHS
from .verify import WriteResult, verify_drawing

__all__ = [
    # registry / scripts
    "Script", "register_script", "unregister_script", "list_scripts",
    "get_script", "glyph_rows_axes", "find_glyph", "BUILTIN_SCRIPTS",
    # composition
    "Segment", "CellInfo", "Composed", "compose_segments",
    "auto_segments", "compose_text_axes",
    # alphabet axis
    "Alphabet", "one_symbol", "two_symbol", "symbol_letter",
    "SYMBOL_POOL", "LETTER_POOL",
    # relation axis
    "Relation", "between_columns", "between_rows",
    "letter_beside_symbol", "parts_touching", "inside_frame",
    "check_between_columns", "check_between_rows",
    "check_letter_beside_symbol", "check_parts_touching",
    "parts_touching_detail", "check_inside_frame",
    "check_frame_rectangle",
    # tasks
    "AxesSpec", "AxesTask", "AxesResult", "build_axes_task",
    "generate_axes_task", "axis_summary",
    # parameter space
    "parameter_space_size", "distinctness_battery",
    "CONTENT_COMBOS", "RELATION_SETS",
]

BBox = Tuple[int, int, int, int]  # x0, y0, x1, y1 inclusive

# ---------------------------------------------------------------------------
# Glyph tables beyond semantic.py: Latin lowercase, German
# extensions, punctuation.  '#' body ink, 'o' dot ink, '.' empty.
# ---------------------------------------------------------------------------

_LOWER = {
    "a": (".....", ".....", ".####", "....#", ".####", "#...#", ".####"),
    "b": ("#....", "#....", "####.", "#...#", "#...#", "#...#", "####."),
    "c": (".....", ".....", ".###.", "#....", "#....", "#....", ".###."),
    "d": ("....#", "....#", ".####", "#...#", "#...#", "#...#", ".####"),
    "e": (".....", ".....", ".###.", "#...#", "#####", "#....", ".###."),
    "f": ("..##.", ".#...", ".#...", "####.", ".#...", ".#...", ".#..."),
    "g": (".....", ".....", ".####", "#...#", ".####", "....#", ".###."),
    "h": ("#....", "#....", "####.", "#...#", "#...#", "#...#", "#...#"),
    "i": ("..o..", ".....", ".##..", "..#..", "..#..", "..#..", ".###."),
    "j": ("...o.", ".....", "..##.", "...#.", "...#.", "#..#.", ".##.."),
    "k": ("#....", "#....", "#..#.", "#.#..", "##...", "#.#..", "#..#."),
    "l": (".##..", "..#..", "..#..", "..#..", "..#..", "..#..", ".###."),
    "m": (".....", ".....", "##.#.", "#.#.#", "#.#.#", "#.#.#", "#.#.#"),
    "n": (".....", ".....", "####.", "#...#", "#...#", "#...#", "#...#"),
    "o": (".....", ".....", ".###.", "#...#", "#...#", "#...#", ".###."),
    "p": (".....", ".....", "####.", "#...#", "####.", "#....", "#...."),
    "q": (".....", ".....", ".####", "#...#", ".####", "....#", "....#"),
    "r": (".....", ".....", "#.##.", "##..#", "#....", "#....", "#...."),
    "s": (".....", ".....", ".####", "#....", ".###.", "....#", "####."),
    "t": (".#...", ".#...", "####.", ".#...", ".#...", ".#...", "..##."),
    "u": (".....", ".....", "#...#", "#...#", "#...#", "#...#", ".####"),
    "v": (".....", ".....", "#...#", "#...#", "#...#", ".#.#.", "..#.."),
    "w": (".....", ".....", "#...#", "#...#", "#.#.#", "#.#.#", ".#.#."),
    "x": (".....", ".....", "#...#", ".#.#.", "..#..", ".#.#.", "#...#"),
    "y": (".....", ".....", "#...#", "#...#", ".#.#.", "..#..", ".#..."),
    "z": (".....", ".....", "#####", "...#.", "..#..", ".#...", "#####"),
}

_UPPER = {ch: GLYPHS[ch] for ch in "ABCDEFGHIJKLMNOPQRSTUVWXYZ"}
_DIGITS = {ch: GLYPHS[ch] for ch in "0123456789"}
_ARABIC = {ch: GLYPHS[ch] for ch in ARABIC_GLYPHS}

# German extensions: diaeresis dots are 'o' ink on their own row
# above the base letter (5x8); sharp-s is its own 5x8 bitmap.
def _umlaut(base_rows: Tuple[str, ...]) -> Tuple[str, ...]:
    return (".o.o.",) + tuple(base_rows)

_GERMAN_EXT = {
    "Ä": _umlaut(_UPPER["A"]), "Ö": _umlaut(_UPPER["O"]),
    "Ü": _umlaut(_UPPER["U"]), "ä": _umlaut(_LOWER["a"]),
    "ö": _umlaut(_LOWER["o"]), "ü": _umlaut(_LOWER["u"]),
    "ß": ("..##.", ".#..#", ".#...", ".###.", ".#..#",
          ".#..#", ".#..#", ".##.."),
}

_PUNCT = {
    ".": (".....", ".....", ".....", ".....", ".....", ".oo..", ".oo.."),
    ",": (".....", ".....", ".....", ".....", ".....", ".oo..", ".o..."),
    "!": ("..#..", "..#..", "..#..", "..#..", ".....", "..o..", "..o.."),
    "?": (".###.", "#...#", "....#", "...#.", "..#..", ".....", "..o.."),
    ":": (".....", "..o..", "..o..", ".....", "..o..", "..o..", "....."),
    ";": (".....", "..o..", "..o..", ".....", ".oo..", ".oo..", ".o..."),
    "'": ("..#..", "..#..", ".#...", ".....", ".....", ".....", "....."),
    '"': (".#.#.", ".#.#.", ".....", ".....", ".....", ".....", "....."),
    "(": ("...#.", "..#..", ".#...", ".#...", ".#...", "..#..", "...#."),
    ")": (".#...", "..#..", "...#.", "...#.", "...#.", "..#..", ".#..."),
    "/": ("....#", "....#", "...#.", "..#..", ".#...", "#....", "#...."),
    "-": GLYPHS["-"],
    "+": GLYPHS["+"],
    "=": (".....", ".....", "#####", ".....", "#####", ".....", "....."),
    "*": (".....", ".#.#.", "..#..", "#####", "..#..", ".#.#.", "....."),
}

# ---------------------------------------------------------------------------
# Script registry (extensible, injectivity-validated)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Script:
    name: str
    glyphs: Dict[str, Tuple[str, ...]]
    rtl: bool = False
    builtin: bool = False


_SCRIPTS: Dict[str, Script] = {}
BUILTIN_SCRIPTS: Tuple[str, ...] = (
    "arabic", "latin", "german", "digits", "punctuation")


def _validate_glyphs(name: str,
                     glyphs: Dict[str, Sequence[str]]
                     ) -> Dict[str, Tuple[str, ...]]:
    if not glyphs:
        raise ValueError(f"script {name!r}: empty glyph table")
    out: Dict[str, Tuple[str, ...]] = {}
    by_bitmap: Dict[Tuple[str, ...], str] = {}
    for ch, rows in glyphs.items():
        if not isinstance(ch, str) or len(ch) != 1:
            raise ValueError(
                f"script {name!r}: glyph key {ch!r} is not one character")
        rows_t = tuple(rows)
        if not rows_t or not all(isinstance(r, str) and r for r in rows_t):
            raise ValueError(f"script {name!r}: glyph {ch!r} has no rows")
        if len({len(r) for r in rows_t}) != 1:
            raise ValueError(
                f"script {name!r}: glyph {ch!r} rows are not rectangular")
        if not all(set(r) <= set("#o.") for r in rows_t):
            raise ValueError(
                f"script {name!r}: glyph {ch!r} uses ink outside '#o.'")
        has_ink = any("#" in r or "o" in r for r in rows_t)
        if not has_ink and ch != " ":
            raise ValueError(
                f"script {name!r}: glyph {ch!r} is inkless "
                f"(only space may be)")
        if rows_t in by_bitmap:
            raise ValueError(
                f"script {name!r}: glyphs {by_bitmap[rows_t]!r} and "
                f"{ch!r} share one bitmap -- ambiguous, rejected")
        by_bitmap[rows_t] = ch
        out[ch] = rows_t
    return out


def register_script(name: str, glyphs: Dict[str, Sequence[str]],
                    rtl: bool = False, replace: bool = False) -> Script:
    """Register a script's glyph table.

    Rejects (ValueError): duplicate bitmaps within the script
    (two characters indistinguishable in a drawing), malformed
    bitmaps, inkless non-space glyphs, and a character that
    already exists in another script with a DIFFERENT bitmap
    (the same character must mean the same glyph everywhere;
    sharing the identical bitmap, as German shares Latin, is
    allowed)."""
    if not isinstance(name, str) or not name or any(
            c.isspace() for c in name):
        raise ValueError(f"script name {name!r} is not a plain token")
    if name in _SCRIPTS and not replace:
        raise ValueError(
            f"script {name!r} already registered (pass replace=True)")
    clean = _validate_glyphs(name, glyphs)
    for other in _SCRIPTS.values():
        if other.name == name:
            continue
        for ch, rows in clean.items():
            if ch in other.glyphs and other.glyphs[ch] != rows:
                raise ValueError(
                    f"character {ch!r} already has a different glyph "
                    f"in script {other.name!r} -- ambiguous, rejected")
    script = Script(name=name, glyphs=clean, rtl=rtl,
                    builtin=name in BUILTIN_SCRIPTS)
    _SCRIPTS[name] = script
    return script


def unregister_script(name: str) -> None:
    script = _SCRIPTS.get(name)
    if script is None:
        raise KeyError(f"no script {name!r} registered")
    if script.builtin:
        raise ValueError(f"builtin script {name!r} cannot be removed")
    del _SCRIPTS[name]


def list_scripts() -> Tuple[str, ...]:
    return tuple(_SCRIPTS)


def get_script(name: str) -> Script:
    try:
        return _SCRIPTS[name]
    except KeyError:
        raise KeyError(f"no script {name!r} registered; "
                       f"have {list_scripts()}") from None


def glyph_rows_axes(ch: str, script: Optional[str] = None
                    ) -> Tuple[str, ...]:
    """Canonical bitmap for ``ch`` (in ``script`` if given, else
    the first registered script containing it).  Raises KeyError
    -- never substitutes a look-alike."""
    if script is not None:
        glyphs = get_script(script).glyphs
        if ch not in glyphs:
            raise KeyError(f"no glyph for {ch!r} in script {script!r}")
        return glyphs[ch]
    for s in _SCRIPTS.values():
        if ch in s.glyphs:
            return s.glyphs[ch]
    raise KeyError(f"no canonical glyph for {ch!r} in any script")


def find_glyph(ch: str) -> Tuple[str, Tuple[str, ...]]:
    for s in _SCRIPTS.values():
        if ch in s.glyphs:
            return s.name, s.glyphs[ch]
    raise KeyError(f"no canonical glyph for {ch!r} in any script")


register_script("arabic", _ARABIC, rtl=True)
register_script("latin", {**_UPPER, **_LOWER, " ": GLYPHS[" "]})
register_script("german",
                {**_UPPER, **_LOWER, **_GERMAN_EXT, " ": GLYPHS[" "]})
register_script("digits", _DIGITS)
register_script("punctuation", _PUNCT)

# ---------------------------------------------------------------------------
# Composition: segments x non-uniform scale x layout
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Segment:
    """One run of text in one script, e.g. Segment('arabic', word)."""
    script: str
    text: str


@dataclass(frozen=True)
class CellInfo:
    ink: str            # '#' body or 'o' dot
    segment: int        # segment index
    script: str
    char: str


@dataclass
class Composed:
    cells: Dict[Tuple[int, int], CellInfo]
    width: int
    height: int
    segment_bboxes: Tuple[BBox, ...]
    segments: Tuple[Segment, ...]


def _coerce_segments(
        segments: "str | Sequence[Segment | Tuple[str, str] | str]"
        ) -> Tuple[Segment, ...]:
    if isinstance(segments, str):
        return auto_segments(segments)
    out: List[Segment] = []
    for seg in segments:
        if isinstance(seg, Segment):
            out.append(seg)
        elif isinstance(seg, str):
            out.extend(auto_segments(seg))
        else:
            script, text = seg
            out.append(Segment(script, text))
    if not out:
        raise ValueError("at least one segment required")
    return tuple(out)


def auto_segments(text: str) -> Tuple[Segment, ...]:
    """Split mixed text into per-script runs: Arabic letters ->
    arabic, German extensions -> german, digits -> digits,
    punctuation -> punctuation, everything else -> latin."""
    if not text:
        raise ValueError("cannot segment empty text")

    def script_of(ch: str) -> str:
        if ch in _ARABIC:
            return "arabic"
        if ch in _GERMAN_EXT:
            return "german"
        if ch.isdigit() and ch in _DIGITS:
            return "digits"
        if ch in _PUNCT:
            return "punctuation"
        return "latin"

    runs: List[Segment] = []
    for ch in text:
        s = script_of(ch)
        if runs and runs[-1].script == s:
            runs[-1] = Segment(s, runs[-1].text + ch)
        else:
            runs.append(Segment(s, ch))
    return tuple(runs)


def _compose_segment(seg: Segment, index: int, scale_x: int,
                     scale_y: int, char_spacing: int
                     ) -> Tuple[Dict[Tuple[int, int], CellInfo], int, int]:
    script = get_script(seg.script)
    if not seg.text:
        raise ValueError(f"segment {index} ({seg.script}) is empty")
    chars = list(seg.text)
    rows_list = [glyph_rows_axes(ch, seg.script) for ch in chars]
    height_px = max(len(r) for r in rows_list)
    widths = [len(r[0]) for r in rows_list]
    width_px = sum(widths) + char_spacing * (len(chars) - 1)
    order = list(range(len(chars)))
    if script.rtl:
        order.reverse()  # first character at the right; no mirroring
    cells: Dict[Tuple[int, int], CellInfo] = {}
    x_px = 0
    for idx in order:
        rows = rows_list[idx]
        y_off = height_px - len(rows)  # bottom-aligned
        for gy, row in enumerate(rows):
            for gx, ink in enumerate(row):
                if ink == ".":
                    continue
                for dy in range(scale_y):
                    for dx in range(scale_x):
                        cells[((x_px + gx) * scale_x + dx,
                               (y_off + gy) * scale_y + dy)] = CellInfo(
                            ink=ink, segment=index,
                            script=seg.script, char=chars[idx])
        x_px += widths[idx] + char_spacing
    return cells, width_px * scale_x, height_px * scale_y


def compose_segments(segments, scale_x: int = 1, scale_y: int = 1,
                     layout: str = "row", char_spacing: int = 1,
                     segment_gap_cells: int = 2) -> Composed:
    """Compose segments into ink cells at non-uniform scale.

    Each glyph pixel becomes a ``scale_x`` by ``scale_y`` block
    (scale_x > scale_y widens, scale_x < scale_y narrows/tallens).
    ``layout='row'``: segment blocks side by side, bottom-aligned,
    ``segment_gap_cells`` empty columns between blocks.
    ``layout='column'``: blocks stacked top to bottom, left-aligned,
    ``segment_gap_cells`` empty rows between blocks.  Arabic
    segments are laid out right-to-left internally."""
    if scale_x < 1 or scale_y < 1:
        raise ValueError("scale_x and scale_y must be >= 1")
    if char_spacing < 0 or segment_gap_cells < 0:
        raise ValueError("spacings must be >= 0")
    if layout not in ("row", "column"):
        raise ValueError(f"unknown layout {layout!r} (row|column)")
    segs = _coerce_segments(segments)
    blocks = [_compose_segment(seg, i, scale_x, scale_y, char_spacing)
              for i, seg in enumerate(segs)]
    if layout == "row":
        width = sum(w for _, w, _ in blocks) \
            + segment_gap_cells * (len(blocks) - 1)
        height = max(h for _, _, h in blocks)
        offsets, x = [], 0
        for _, w, h in blocks:
            offsets.append((x, height - h))
            x += w + segment_gap_cells
    else:
        width = max(w for _, w, _ in blocks)
        height = sum(h for _, _, h in blocks) \
            + segment_gap_cells * (len(blocks) - 1)
        offsets, y = [], 0
        for _, w, h in blocks:
            offsets.append((0, y))
            y += h + segment_gap_cells
    cells: Dict[Tuple[int, int], CellInfo] = {}
    bboxes: List[BBox] = []
    for (block_cells, w, h), (ox, oy) in zip(blocks, offsets):
        for (cx, cy), info in block_cells.items():
            cells[(ox + cx, oy + cy)] = info
        bboxes.append((ox, oy, ox + w - 1, oy + h - 1))
    return Composed(cells=cells, width=width, height=height,
                    segment_bboxes=tuple(bboxes), segments=segs)


def compose_text_axes(text: str, **kwargs) -> Composed:
    """Compose mixed-language text (auto-segmented by script)."""
    return compose_segments(auto_segments(text), **kwargs)

# ---------------------------------------------------------------------------
# Drawing-alphabet axis
# ---------------------------------------------------------------------------

#: Plain-grid symbols the generator draws from.  Any single
#: non-'.' character is accepted by the API, including canonical
#: delimiters ('=', ',', ...) via internal aliases.
SYMBOL_POOL: Tuple[str, ...] = tuple("+_=#@~*-/%&?!$^")
LETTER_POOL: Tuple[str, ...] = tuple(
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz")

_PLAIN_ALIASES = {"=": "eq", ",": "comma", ":": "colon",
                  ";": "semi", "|": "pipe"}


def _internal_token(plain: str) -> str:
    if is_valid_token(plain):
        return plain
    if plain in _PLAIN_ALIASES:
        return _PLAIN_ALIASES[plain]
    raise ValueError(f"symbol {plain!r} cannot be an engine token")


def _validate_plain_symbol(sym: str, what: str = "symbol") -> None:
    if not isinstance(sym, str) or len(sym) != 1:
        raise ValueError(f"{what} {sym!r} is not one character")
    if sym == ".":
        raise ValueError(f"{what} '.' is the empty-cell marker, "
                         f"cannot be a drawing symbol")
    if sym.isspace():
        raise ValueError(f"{what} {sym!r} is whitespace")
    _internal_token(sym)  # raises if unusable as a token


@dataclass(frozen=True)
class Alphabet:
    """Drawing alphabet: which plain characters filled cells use.

    kind='one_symbol':     every filled cell is symbols[0].
    kind='two_symbol':     pattern 'body_dot' (body ink symbols[0],
                           dot ink symbols[1]), 'checker' (filled
                           cells alternate by (x+y) parity), or
                           'fg_bg' (filled symbols[0], EMPTY cells
                           symbols[1] instead of '.').
    kind='symbol_letter':  filled cells alternate symbols[0] and
                           ``letter`` by ``pattern``: 'parity'
                           ((x+y) even -> symbol), 'row', 'column',
                           or 'sequential' (row-major order of
                           filled cells, symbol first)."""
    kind: str
    symbols: Tuple[str, ...]
    pattern: str = ""
    letter: str = ""

    def __post_init__(self) -> None:
        if self.kind == "one_symbol":
            if len(self.symbols) != 1:
                raise ValueError("one_symbol needs exactly one symbol")
        elif self.kind == "two_symbol":
            if len(self.symbols) != 2:
                raise ValueError("two_symbol needs exactly two symbols")
            if self.pattern not in ("body_dot", "checker", "fg_bg"):
                raise ValueError(
                    f"two_symbol pattern {self.pattern!r} "
                    f"(body_dot|checker|fg_bg)")
        elif self.kind == "symbol_letter":
            if len(self.symbols) != 1:
                raise ValueError("symbol_letter needs exactly one symbol")
            if self.pattern not in ("parity", "row", "column",
                                    "sequential"):
                raise ValueError(
                    f"symbol_letter rule {self.pattern!r} "
                    f"(parity|row|column|sequential)")
            _validate_plain_symbol(self.letter, "letter")
            if not self.letter.isalpha():
                raise ValueError(
                    f"symbol_letter letter {self.letter!r} is not a letter")
        else:
            raise ValueError(f"unknown alphabet kind {self.kind!r}")
        for sym in self.symbols:
            _validate_plain_symbol(sym)
        if len(set(self.symbols)) != len(self.symbols):
            raise ValueError(f"alphabet symbols {self.symbols} not distinct")
        if self.letter and self.letter in self.symbols:
            raise ValueError("symbol_letter letter equals its symbol")

    @property
    def plain_chars(self) -> Tuple[str, ...]:
        """Plain characters used for FILLED cells."""
        if self.kind == "symbol_letter":
            return (self.symbols[0], self.letter)
        if self.kind == "two_symbol" and self.pattern == "fg_bg":
            return (self.symbols[0],)
        return self.symbols

    @property
    def empty_char(self) -> str:
        if self.kind == "two_symbol" and self.pattern == "fg_bg":
            return self.symbols[1]
        return "."

    def symbol_for(self, x: int, y: int, ink: str, seq: int) -> str:
        """Plain character for a filled content cell at (x, y);
        ``seq`` is its row-major index among filled content cells."""
        if self.kind == "one_symbol":
            return self.symbols[0]
        if self.kind == "two_symbol":
            if self.pattern == "body_dot":
                return self.symbols[0] if ink == "#" else self.symbols[1]
            if self.pattern == "checker":
                return self.symbols[(x + y) % 2]
            return self.symbols[0]  # fg_bg foreground
        # symbol_letter
        if self.pattern == "parity":
            return self.symbols[0] if (x + y) % 2 == 0 else self.letter
        if self.pattern == "row":
            return self.symbols[0] if y % 2 == 0 else self.letter
        if self.pattern == "column":
            return self.symbols[0] if x % 2 == 0 else self.letter
        return self.symbols[0] if seq % 2 == 0 else self.letter

    def describe(self) -> str:
        if self.kind == "one_symbol":
            return f"only the symbol {self.symbols[0]!r} for every filled cell"
        if self.kind == "two_symbol":
            a, b = self.symbols
            if self.pattern == "body_dot":
                return (f"the symbol {a!r} for body cells and {b!r} "
                        f"for dot cells (umlaut/Arabic dots and "
                        f"punctuation dots)")
            if self.pattern == "checker":
                return (f"filled cells alternate {a!r} where x+y is "
                        f"even and {b!r} where x+y is odd")
            return (f"the symbol {a!r} for filled cells and {b!r} "
                    f"for empty cells (no '.' anywhere)")
        s, letter = self.symbols[0], self.letter
        rule = {
            "parity": f"{s!r} where x+y is even, {letter!r} where odd",
            "row": f"{s!r} on even rows, {letter!r} on odd rows",
            "column": f"{s!r} on even columns, {letter!r} on odd columns",
            "sequential": (f"alternating {s!r}, {letter!r}, {s!r}, ... "
                           f"in row-major order over the answer's "
                           f"filled cells (relation symbols excluded)"),
        }[self.pattern]
        return f"filled cells alternate symbol and letter: {rule}"


def one_symbol(symbol: str) -> Alphabet:
    return Alphabet("one_symbol", (symbol,))


def two_symbol(first: str, second: str,
               pattern: str = "body_dot") -> Alphabet:
    return Alphabet("two_symbol", (first, second), pattern=pattern)


def symbol_letter(symbol: str, letter: str,
                  rule: str = "parity") -> Alphabet:
    return Alphabet("symbol_letter", (symbol,), pattern=rule,
                    letter=letter)

# ---------------------------------------------------------------------------
# Meeting / adjacency relation axis: checkable predicates on a
# plain grid (tuple of equal-length strings).
# ---------------------------------------------------------------------------

def _cell(rows: Sequence[str], x: int, y: int) -> Optional[str]:
    if 0 <= y < len(rows) and 0 <= x < len(rows[y]):
        return rows[y][x]
    return None


def check_between_columns(rows: Sequence[str], bbox: BBox,
                          left: str, right: str) -> bool:
    """Answer between two symbols that touch it: the column
    immediately left of the answer bbox is all ``left`` and the
    column immediately right is all ``right``, over exactly the
    bbox's rows."""
    x0, y0, x1, y1 = bbox
    if x0 < 1 or x1 + 1 >= (len(rows[0]) if rows else 0):
        return False
    return (all(_cell(rows, x0 - 1, y) == left
                for y in range(y0, y1 + 1))
            and all(_cell(rows, x1 + 1, y) == right
                    for y in range(y0, y1 + 1)))


def check_between_rows(rows: Sequence[str], bbox: BBox,
                       top: str, bottom: str) -> bool:
    """Row analogue of :func:`check_between_columns`."""
    x0, y0, x1, y1 = bbox
    if y0 < 1 or y1 + 1 >= len(rows):
        return False
    return (all(_cell(rows, x, y0 - 1) == top
                for x in range(x0, x1 + 1))
            and all(_cell(rows, x, y1 + 1) == bottom
                    for x in range(x0, x1 + 1)))


def check_letter_beside_symbol(rows: Sequence[str], letter: str,
                               symbol: str) -> bool:
    """Some ``letter`` cell is edge-adjacent (shares a side) with
    some ``symbol`` cell, anywhere in the grid."""
    for y, row in enumerate(rows):
        for x, ch in enumerate(row):
            if ch != letter:
                continue
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                if _cell(rows, x + dx, y + dy) == symbol:
                    return True
    return False


def parts_touching_detail(rows: Sequence[str], bbox_a: BBox,
                          bbox_b: BBox, empty: str = ".") -> Dict[str, bool]:
    """Part A touching part B, two readings reported separately:
    ``bbox_adjacent`` (bounding boxes share an edge line with
    overlapping span, no gap column/row) and ``ink_adjacent``
    (a filled cell of A edge-adjacent to a filled cell of B)."""
    ax0, ay0, ax1, ay1 = bbox_a
    bx0, by0, bx1, by1 = bbox_b
    y_overlap = ay0 <= by1 and by0 <= ay1
    x_overlap = ax0 <= bx1 and bx0 <= ax1
    bbox_adjacent = bool(
        ((ax1 + 1 == bx0 or bx1 + 1 == ax0) and y_overlap)
        or ((ay1 + 1 == by0 or by1 + 1 == ay0) and x_overlap))
    ink_b = {(x, y) for y in range(by0, by1 + 1)
             for x in range(bx0, bx1 + 1)
             if _cell(rows, x, y) not in (None, empty)}
    ink_adjacent = False
    for y in range(ay0, ay1 + 1):
        for x in range(ax0, ax1 + 1):
            if _cell(rows, x, y) in (None, empty):
                continue
            if any((x + dx, y + dy) in ink_b
                   for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))):
                ink_adjacent = True
    return {"bbox_adjacent": bbox_adjacent,
            "ink_adjacent": ink_adjacent}


def check_parts_touching(rows: Sequence[str], bbox_a: BBox,
                         bbox_b: BBox, empty: str = ".") -> bool:
    """True iff the parts meet: bbox edge-adjacency or ink
    edge-adjacency (see :func:`parts_touching_detail`)."""
    detail = parts_touching_detail(rows, bbox_a, bbox_b, empty)
    return detail["bbox_adjacent"] or detail["ink_adjacent"]


def check_frame_rectangle(rows: Sequence[str], frame_bbox: BBox,
                          frame_symbol: str,
                          inner_bbox: Optional[BBox] = None) -> bool:
    """The border of ``frame_bbox`` is all ``frame_symbol`` and
    (if given) ``inner_bbox`` lies strictly inside it."""
    fx0, fy0, fx1, fy1 = frame_bbox
    if fx0 < 0 or fy0 < 0 or fy1 >= len(rows) \
            or fx1 >= (len(rows[0]) if rows else 0):
        return False
    border_ok = (
        all(_cell(rows, x, fy0) == frame_symbol
            for x in range(fx0, fx1 + 1))
        and all(_cell(rows, x, fy1) == frame_symbol
                for x in range(fx0, fx1 + 1))
        and all(_cell(rows, fx0, y) == frame_symbol
                for y in range(fy0, fy1 + 1))
        and all(_cell(rows, fx1, y) == frame_symbol
                for y in range(fy0, fy1 + 1)))
    if not border_ok:
        return False
    if inner_bbox is not None:
        ix0, iy0, ix1, iy1 = inner_bbox
        return fx0 < ix0 and ix1 < fx1 and fy0 < iy0 and iy1 < fy1
    return True


def check_inside_frame(rows: Sequence[str], bbox: BBox,
                       frame_symbol: str, gap: int = 1) -> bool:
    """Part inside a frame: a ``frame_symbol`` rectangle surrounds
    ``bbox`` with ``gap`` empty cells between bbox and frame."""
    x0, y0, x1, y1 = bbox
    frame = (x0 - gap - 1, y0 - gap - 1, x1 + gap + 1, y1 + gap + 1)
    return check_frame_rectangle(rows, frame, frame_symbol, bbox)


@dataclass(frozen=True)
class Relation:
    """One meeting/adjacency constraint.

    kind: 'between_columns' (first=left, second=right symbols),
    'between_rows' (first=top, second=bottom),
    'letter_beside_symbol' (first=letter, second=symbol),
    'parts_touching' (part_a, part_b segment indices),
    'inside_frame' (first=frame symbol, gap empty cells)."""
    kind: str
    first: str = ""
    second: str = ""
    gap: int = 1
    part_a: int = 0
    part_b: int = 1

    def __post_init__(self) -> None:
        if self.kind in ("between_columns", "between_rows",
                         "letter_beside_symbol"):
            _validate_plain_symbol(self.first, "relation symbol")
            _validate_plain_symbol(self.second, "relation symbol")
            if self.first == self.second:
                raise ValueError(
                    f"{self.kind}: the two symbols must differ")
            if self.kind == "letter_beside_symbol" \
                    and not self.first.isalpha():
                raise ValueError("letter_beside_symbol: first must "
                                 "be a letter")
        elif self.kind == "inside_frame":
            _validate_plain_symbol(self.first, "frame symbol")
            if self.gap < 0:
                raise ValueError("inside_frame gap must be >= 0")
        elif self.kind == "parts_touching":
            if self.part_a == self.part_b or self.part_a < 0 \
                    or self.part_b < 0:
                raise ValueError("parts_touching needs two distinct "
                                 "segment indices")
        else:
            raise ValueError(f"unknown relation kind {self.kind!r}")

    @property
    def decoration_symbols(self) -> Tuple[str, ...]:
        if self.kind in ("between_columns", "between_rows",
                         "letter_beside_symbol"):
            return (self.first, self.second)
        if self.kind == "inside_frame":
            return (self.first,)
        return ()

    def check(self, rows: Sequence[str], context: Dict[str, object]
              ) -> bool:
        """Machine-check this relation on a plain grid.
        ``context`` carries answer_bbox, segment_bboxes,
        frame_bbox, empty_char (as built by the task)."""
        bbox = context["answer_bbox"]  # type: ignore[assignment]
        if self.kind == "between_columns":
            return check_between_columns(rows, bbox, self.first,
                                         self.second)
        if self.kind == "between_rows":
            return check_between_rows(rows, bbox, self.first,
                                      self.second)
        if self.kind == "letter_beside_symbol":
            return check_letter_beside_symbol(rows, self.first,
                                              self.second)
        if self.kind == "parts_touching":
            seg_bboxes = context["segment_bboxes"]  # type: ignore[assignment]
            return check_parts_touching(
                rows, seg_bboxes[self.part_a], seg_bboxes[self.part_b],
                empty=str(context.get("empty_char", ".")))
        # inside_frame
        frame_bbox = context.get("frame_bbox")
        if frame_bbox is not None:
            return check_frame_rectangle(rows, frame_bbox, self.first,
                                         bbox)
        return check_inside_frame(rows, bbox, self.first, self.gap)


def between_columns(left: str, right: str) -> Relation:
    return Relation("between_columns", left, right)


def between_rows(top: str, bottom: str) -> Relation:
    return Relation("between_rows", top, bottom)


def letter_beside_symbol(letter: str, symbol: str) -> Relation:
    return Relation("letter_beside_symbol", letter, symbol)


def parts_touching(part_a: int = 0, part_b: int = 1) -> Relation:
    return Relation("parts_touching", part_a=part_a, part_b=part_b)


def inside_frame(frame_symbol: str, gap: int = 1) -> Relation:
    return Relation("inside_frame", frame_symbol, gap=gap)

# ---------------------------------------------------------------------------
# Task construction
# ---------------------------------------------------------------------------

@dataclass
class AxesSpec:
    """One point in the axis product.  ``width``/``height`` force
    an exact grid size (raise if content+relations do not fit --
    never clip); None sizes the grid to content plus ``padding``."""
    segments: object                      # str | [(script, text)] | [Segment]
    alphabet: Alphabet
    scale_x: int = 1
    scale_y: int = 1
    layout: str = "row"
    relations: Tuple[Relation, ...] = ()
    width: Optional[int] = None
    height: Optional[int] = None
    padding: int = 2
    color: str = "red"
    char_spacing: int = 1
    segment_gap_cells: Optional[int] = None  # None: 2, or 0 if touching
    public_count: bool = True


def _private_rules(ideal: Drawing, color: str) -> Tuple[Rule, ...]:
    """Engine-private constraints pinning the ideal exactly (as in
    semantic.py, generalised to many symbols): exclusion cover of
    all empty cells + exact total + exact count per symbol +
    position pinning of every non-majority symbol's cells (the
    majority symbol is then forced).  Never shown to the model."""
    filled = {(b.x, b.y) for b in ideal.filled_cells()}
    comp: Dict[int, Tuple[Tuple[int, int], ...]] = {}
    for x in range(ideal.width):
        intervals: List[List[int]] = []
        for y in range(ideal.height):
            if (x, y) in filled:
                continue
            if intervals and y == intervals[-1][1] + 1:
                intervals[-1][1] = y
            else:
                intervals.append([y, y])
        comp[x] = tuple((a, b) for a, b in intervals)
    rules: List[Rule] = []
    x = 0
    while x < ideal.width:
        x1 = x
        while x1 + 1 < ideal.width and comp[x1 + 1] == comp[x]:
            x1 += 1
        for (y0, y1) in comp[x]:
            rules.append(Rule("exclusion", rule_params(
                "exclusion", x0=str(x), y0=str(y0),
                x1=str(x1), y1=str(y1))))
        x = x1 + 1
    rules.append(Rule("equal_division", rule_params(
        "equal_division", target="color", values=color,
        each=str(ideal.n_filled))))
    used = ideal.symbols_used()
    for sym in used:
        rules.append(Rule("count", rule_params(
            "count", target="symbol", value=sym,
            n=str(ideal.count_by_symbol(sym)), op="==")))
    if len(used) > 1:
        majority = max(used, key=ideal.count_by_symbol)
        for b in ideal.filled_cells():
            if b.symbol != majority:
                rules.append(Rule("position", rule_params(
                    "position", x=str(b.x), y=str(b.y),
                    color=b.color, symbol=b.symbol)))
    return tuple(rules)


@dataclass
class AxesResult:
    write: WriteResult
    relation_results: Tuple[bool, ...]
    diagnostics: Dict[str, object]
    form_issues: List[str] = field(default_factory=list)

    @property
    def verdict(self) -> float:
        return self.write.verdict

    def to_dict(self) -> Dict[str, object]:
        return {
            "verdict": self.verdict,
            "relation_results": list(self.relation_results),
            "diagnostics": self.diagnostics,
            "form_issues": list(self.form_issues),
            "write": self.write.to_dict(),
        }


@dataclass
class AxesTask:
    task: Task
    spec: AxesSpec
    segments: Tuple[Segment, ...]
    answer_bbox: BBox
    segment_bboxes: Tuple[BBox, ...]
    frame_bbox: Optional[BBox]
    plain_ideal_rows: Tuple[str, ...]
    content_positions: frozenset
    decoration_cells: Dict[Tuple[int, int], str]
    internal_by_plain: Dict[str, str]
    plain_by_internal: Dict[str, str]

    @property
    def prompt(self) -> str:
        return self.task.prompt

    @property
    def ideal(self) -> Drawing:
        return self.task.ideal

    @property
    def alphabet(self) -> Alphabet:
        return self.spec.alphabet

    @property
    def relations(self) -> Tuple[Relation, ...]:
        return self.spec.relations

    def relation_context(self) -> Dict[str, object]:
        return {"answer_bbox": self.answer_bbox,
                "segment_bboxes": self.segment_bboxes,
                "frame_bbox": self.frame_bbox,
                "empty_char": self.alphabet.empty_char}

    def check_relations(self, rows: Sequence[str]) -> Tuple[bool, ...]:
        ctx = self.relation_context()
        return tuple(rel.check(rows, ctx) for rel in self.relations)

    def plain_rows_of(self, drawing: Drawing) -> Tuple[str, ...]:
        empty = self.alphabet.empty_char
        return tuple(
            "".join(self.plain_by_internal.get(b.symbol, b.symbol)
                    if b is not None else empty for b in row)
            for row in drawing.cells)

    def verify_axes_drawing(self, drawing: Drawing) -> AxesResult:
        rows = self.plain_rows_of(drawing)
        return self._score(drawing, rows, [])

    def verify_axes_answer(self, answer: str) -> AxesResult:
        """Score a plain-grid answer: exactly ``height`` lines of
        ``width`` characters from the allowed plain alphabet
        (content symbols + decoration symbols + empty char)."""
        width, height = self.task.width, self.task.height
        empty = self.alphabet.empty_char
        allowed = set(self.internal_by_plain) | {empty}
        lines = [ln.rstrip("\n") for ln in answer.strip("\n").split("\n")]
        issues: List[str] = []
        if len(lines) != height:
            issues.append(f"answer has {len(lines)} lines, "
                          f"expected {height}")
        # Unknown-symbol cells are kept under a sentinel token
        # distinct from every configured internal token, so
        # extra unknown ink is one content mismatch plus one
        # form issue per cell (mirrors Rust; dropping it hid
        # background ink from the content score).
        unknown_token = "unknown_token"
        while unknown_token in self.internal_by_plain.values():
            unknown_token += "x"
        blocks: List[Block] = []
        for y, line in enumerate(lines[:height]):
            if len(line) != width:
                issues.append(f"line {y} has {len(line)} cells, "
                              f"expected {width}")
            for x, ch in enumerate(line[:width]):
                if ch == empty:
                    continue
                if ch not in allowed:
                    issues.append(f"line {y} cell {x}: symbol {ch!r} "
                                  f"not allowed")
                    blocks.append(Block(
                        x=x, y=y, color=self.spec.color,
                        symbol=unknown_token))
                    continue
                blocks.append(Block(
                    x=x, y=y, color=self.spec.color,
                    symbol=self.internal_by_plain[ch]))
        drawing = Drawing.from_cells(width, height, blocks)
        # Normalised plain rows for relation checkers (pad/truncate).
        rows = tuple(
            (lines[y] if y < len(lines) else "").ljust(width, empty)[:width]
            for y in range(height))
        return self._score(drawing, rows, issues)

    def _score(self, drawing: Drawing, rows: Tuple[str, ...],
               issues: List[str]) -> AxesResult:
        # Alphabet symbols absent from the ideal's filled answer
        # cells are not promised by the prompt; using one is a
        # form issue per cell, content still counted (Rust).
        present = {
            self.plain_by_internal.get(
                self.ideal.cells[y][x].symbol,
                self.ideal.cells[y][x].symbol)
            for (x, y) in self.content_positions
            if self.ideal.cells[y][x] is not None}
        forbidden = {sym for sym in self.alphabet.plain_chars
                     if sym != self.alphabet.empty_char
                     and sym not in present}
        if forbidden:
            issues = list(issues)
            for b in drawing.filled_cells():
                plain = self.plain_by_internal.get(b.symbol, b.symbol)
                if plain in forbidden:
                    issues.append(
                        f"line {b.y} cell {b.x}: symbol {plain!r} "
                        f"not allowed")
        write = verify_drawing(self.task, drawing)
        if issues:
            write.verdict = 0.0
            write.result = 0.0
            write.form_issues = issues + list(write.form_issues)
            write.form_issue_count = len(write.form_issues)
            write.form_score = max(0.0, 1.0 - len(issues)
                                   / max(1, self.task.height))
        relation_results = self.check_relations(rows)
        # Per-axis diagnostics.
        ideal = self.ideal
        seg_correct = [0] * len(self.segments)
        seg_total = [0] * len(self.segments)
        # segment of each content position, from ideal geometry:
        # content positions inside a segment bbox belong to it
        # (segment bboxes are disjoint by construction).
        def segment_of(x: int, y: int) -> Optional[int]:
            for i, (x0, y0, x1, y1) in enumerate(self.segment_bboxes):
                if x0 <= x <= x1 and y0 <= y <= y1:
                    return i
            return None
        content_correct = 0
        both_filled = 0
        symbol_correct = 0
        for (x, y) in self.content_positions:
            seg = segment_of(x, y)
            if seg is not None:
                seg_total[seg] += 1
            ans, ref = drawing.at(x, y), ideal.at(x, y)
            if ans is not None and ref is not None:
                both_filled += 1
                if ans.symbol == ref.symbol:
                    symbol_correct += 1
                    content_correct += 1
                    if seg is not None:
                        seg_correct[seg] += 1
        n_content = len(self.content_positions)
        filled_ans = drawing.filled_cells()
        if filled_ans:
            xs = [b.x for b in filled_ans]
            ys = [b.y for b in filled_ans]
            ans_bbox: Optional[BBox] = (min(xs), min(ys),
                                        max(xs), max(ys))
        else:
            ans_bbox = None
        ix = [b.x for b in ideal.filled_cells()]
        iy = [b.y for b in ideal.filled_cells()]
        ideal_ink_bbox = (min(ix), min(iy), max(ix), max(iy))
        diagnostics: Dict[str, object] = {
            "content_score": (content_correct / n_content
                              if n_content else 1.0),
            "segment_scores": [
                (seg_correct[i] / seg_total[i] if seg_total[i] else 1.0)
                for i in range(len(self.segments))],
            "scripts": [s.script for s in self.segments],
            "alphabet_symbol_accuracy": (
                symbol_correct / both_filled if both_filled else 0.0),
            "scale_x": self.spec.scale_x,
            "scale_y": self.spec.scale_y,
            "layout": self.spec.layout,
            "answer_ink_bbox": ans_bbox,
            "ideal_ink_bbox": ideal_ink_bbox,
            "ink_bbox_exact": ans_bbox == ideal_ink_bbox,
            "relations": [
                {"kind": rel.kind, "satisfied": ok}
                for rel, ok in zip(self.relations, relation_results)],
            "all_relations_satisfied": all(relation_results),
        }
        return AxesResult(write=write,
                          relation_results=relation_results,
                          diagnostics=diagnostics,
                          form_issues=issues)


def build_axes_task(spec: AxesSpec, seed: int = 0,
                    certify: bool = True) -> AxesTask:
    """Build one task at one point of the axis product.

    Raises ValueError on any invalid axis combination or if the
    content+relations do not fit a forced grid (never clips)."""
    alphabet = spec.alphabet
    relations = tuple(spec.relations)
    if spec.padding < 0:
        raise ValueError("padding must be >= 0")
    if not is_valid_token(spec.color):
        raise ValueError(f"invalid colour {spec.color!r}")
    segments = _coerce_segments(spec.segments)
    touching = [r for r in relations if r.kind == "parts_touching"]
    for rel in touching:
        if max(rel.part_a, rel.part_b) >= len(segments):
            raise ValueError(
                "parts_touching needs that many segments")
    gap = spec.segment_gap_cells
    if gap is None:
        gap = 0 if touching else 2
    if touching and gap != 0:
        raise ValueError(
            "parts_touching requires segment_gap_cells=0 "
            "(parts must meet with no empty column/row between)")
    # Decoration symbols must be identifiable: distinct from the
    # alphabet's plain chars (incl. fg_bg background) and from
    # each other.
    deco_symbols: List[str] = []
    for rel in relations:
        for sym in rel.decoration_symbols:
            if sym in alphabet.plain_chars or sym == alphabet.empty_char:
                raise ValueError(
                    f"relation symbol {sym!r} collides with the "
                    f"drawing alphabet -- not identifiable")
            if sym in deco_symbols:
                raise ValueError(
                    f"relation symbol {sym!r} used by two relations "
                    f"-- not identifiable")
            deco_symbols.append(sym)
    for rel in relations:
        if rel.kind == "letter_beside_symbol" \
                and rel.first in alphabet.plain_chars:
            raise ValueError(
                f"beside-letter {rel.first!r} collides with the "
                f"drawing alphabet -- not identifiable")

    composed = compose_segments(
        segments, scale_x=spec.scale_x, scale_y=spec.scale_y,
        layout=spec.layout, char_spacing=spec.char_spacing,
        segment_gap_cells=gap)
    cw, ch = composed.width, composed.height

    # Decoration cells in content-relative coordinates.
    deco: Dict[Tuple[int, int], str] = {}

    def put(x: int, y: int, sym: str) -> None:
        if (x, y) in composed.cells:
            raise ValueError("relation decoration overlaps content")
        if (x, y) in deco and deco[(x, y)] != sym:
            raise ValueError("relation decorations overlap")
        deco[(x, y)] = sym

    has_between_rows = any(r.kind == "between_rows" for r in relations)
    beside_at: Optional[Tuple[int, int]] = None
    for rel in relations:
        if rel.kind == "between_columns":
            for y in range(ch):
                put(-1, y, rel.first)
                put(cw, y, rel.second)
        elif rel.kind == "between_rows":
            for x in range(cw):
                put(x, -1, rel.first)
                put(x, ch, rel.second)
        elif rel.kind == "letter_beside_symbol":
            pair_y = ch + 2 if has_between_rows else ch + 1
            put(0, pair_y, rel.first)
            put(1, pair_y, rel.second)
            beside_at = (0, pair_y)
    frame_rel: Optional[Tuple[BBox, str]] = None
    frame_rels = [r for r in relations if r.kind == "inside_frame"]
    if len(frame_rels) > 1:
        raise ValueError("at most one inside_frame relation")
    if frame_rels:
        rel = frame_rels[0]
        xs = [0, cw - 1] + [x for x, _ in deco]
        ys = [0, ch - 1] + [y for _, y in deco]
        fx0 = min(xs) - rel.gap - 1
        fy0 = min(ys) - rel.gap - 1
        fx1 = max(xs) + rel.gap + 1
        fy1 = max(ys) + rel.gap + 1
        for x in range(fx0, fx1 + 1):
            put(x, fy0, rel.first)
            put(x, fy1, rel.first)
        for y in range(fy0, fy1 + 1):
            put(fx0, y, rel.first)
            put(fx1, y, rel.first)
        frame_rel = ((fx0, fy0, fx1, fy1), rel.first)

    all_x = [0, cw - 1] + [x for x, _ in deco]
    all_y = [0, ch - 1] + [y for _, y in deco]
    min_x, max_x = min(all_x), max(all_x)
    min_y, max_y = min(all_y), max(all_y)
    extent_w, extent_h = max_x - min_x + 1, max_y - min_y + 1
    width = spec.width if spec.width is not None \
        else extent_w + 2 * spec.padding
    height = spec.height if spec.height is not None \
        else extent_h + 2 * spec.padding
    if extent_w > width or extent_h > height:
        raise ValueError(
            f"content+relations need {extent_w}x{extent_h}, forced "
            f"grid is {width}x{height} -- refusing to clip")
    ox = (width - extent_w) // 2 - min_x
    oy = (height - extent_h) // 2 - min_y

    # Alphabet symbol assignment in row-major order of content.
    content_plain: Dict[Tuple[int, int], str] = {}
    for seq, ((x, y), info) in enumerate(
            sorted(composed.cells.items(), key=lambda kv: (kv[0][1],
                                                           kv[0][0]))):
        content_plain[(x + ox, y + oy)] = alphabet.symbol_for(
            x + ox, y + oy, info.ink, seq)
    deco_final = {(x + ox, y + oy): sym for (x, y), sym in deco.items()}

    internal_by_plain: Dict[str, str] = {}
    for sym in list(alphabet.plain_chars) + deco_symbols:
        internal_by_plain[sym] = _internal_token(sym)
    if len(set(internal_by_plain.values())) != len(internal_by_plain):
        raise ValueError("plain symbols map to colliding internal tokens")
    plain_by_internal = {v: k for k, v in internal_by_plain.items()}

    blocks = [Block(x=x, y=y, color=spec.color,
                    symbol=internal_by_plain[sym])
              for (x, y), sym in
              {**content_plain, **deco_final}.items()]
    ideal = Drawing.from_cells(width, height, blocks)
    empty = alphabet.empty_char
    grid = [[empty] * width for _ in range(height)]
    for (x, y), sym in {**content_plain, **deco_final}.items():
        grid[y][x] = sym
    plain_rows = tuple("".join(row) for row in grid)

    answer_bbox = (ox, oy, ox + cw - 1, oy + ch - 1)
    segment_bboxes = tuple(
        (x0 + ox, y0 + oy, x1 + ox, y1 + oy)
        for (x0, y0, x1, y1) in composed.segment_bboxes)
    frame_bbox = None
    if frame_rel is not None:
        (fx0, fy0, fx1, fy1), _ = frame_rel
        frame_bbox = (fx0 + ox, fy0 + oy, fx1 + ox, fy1 + oy)

    rules = _private_rules(ideal, spec.color)
    symbols = tuple(sorted(internal_by_plain.values()))
    unique, method = False, "axes-construction"
    detail = ("ideal correct by construction (glyph composition + "
              "relation decorations); private constraints pin the "
              "ideal; public conditions alone do not")
    if certify:
        t0 = time.time()
        result = prove_unique(rules, ideal, width, height,
                              [spec.color], list(symbols))
        if result.status == "proven":
            unique = True
            method = "propagation(private-constraints)"
            detail += f"; prove_unique certified in {time.time() - t0:.2f}s"
        else:
            detail += (f"; prove_unique status={result.status} "
                       f"(not certified at this size)")

    # Prompt-only fairness fix mirrored from Rust (2026-12-20):
    # composition blocks, literal body/dot/absent statements,
    # direction and glyph-cell sizes.  Ideal/spec/seeds fixed.
    def _direction(seg):
        if get_script(seg.script).rtl and seg.script == "arabic":
            return (" (Arabic letters in isolated forms, read "
                    "right to left, first character rightmost, "
                    "glyphs not mirrored)")
        if get_script(seg.script).rtl:
            return (" (read right to left, first character "
                    "rightmost, glyphs not mirrored)")
        return " (read left to right, first character leftmost)"
    seg_text = "; ".join(
        f"part {i}: the {seg.script} text {seg.text!r}"
        + _direction(seg)
        for i, seg in enumerate(segments))
    glyph_sizes = "; ".join(
        f"part {i}: " + " and ".join(
            f"{w} wide by {h} tall" for (w, h) in sorted({
                (len(glyph_rows_axes(ch, seg.script)[0]),
                 len(glyph_rows_axes(ch, seg.script)))
                for ch in seg.text}))
        for i, seg in enumerate(segments))
    has_dot_ink = any(info.ink == "o"
                      for info in composed.cells.values())
    has_body_ink = any(info.ink == "#"
                       for info in composed.cells.values())
    body_dot = (alphabet.kind == "two_symbol"
                and alphabet.pattern == "body_dot")
    if body_dot and has_body_ink and not has_dot_ink:
        alphabet_text = (
            f"only the symbol {alphabet.symbols[0]!r} for every "
            "filled answer cell; there are no dot cells in this "
            "drawing")
    elif body_dot and has_dot_ink and not has_body_ink:
        alphabet_text = (
            f"only the symbol {alphabet.symbols[1]!r} for every "
            "filled answer cell; there are no body cells in this "
            "drawing, every filled answer cell is a dot cell")
    elif not has_dot_ink and not has_body_ink:
        alphabet_text = ("no filled answer cells; there are no "
                         "dot cells in this drawing")
    else:
        alphabet_text = (alphabet.describe()
                         .replace("for every filled cell",
                                  "for every filled answer cell")
                         .replace("filled cells alternate",
                                  "filled answer cells alternate")
                         .replace("for filled cells and",
                                  "for filled answer cells and"))
        if has_dot_ink and alphabet.kind == "one_symbol":
            alphabet_text += (
                "; the glyphs' dot cells are drawn with the same "
                f"symbol {alphabet.symbols[0]!r} as the body and "
                "are not distinguished from body cells")
        elif has_dot_ink and not body_dot:
            alphabet_text += (
                "; dot cells follow the same rule as body cells "
                "and are not distinguished by ink class")
        elif not has_dot_ink:
            alphabet_text += "; there are no dot cells in this drawing"
    present = set(content_plain.values())
    absent = [sym for sym in alphabet.plain_chars
              if sym not in present]
    absent_text = ""
    if absent and not body_dot and content_plain:
        absent_text = (
            " The symbol(s) "
            + ", ".join(repr(sym) for sym in absent)
            + " do not appear among the answer's filled cells.")
    layout_text = (
        f"the parts side by side left to right, bottom-aligned, "
        f"with {gap} empty column(s) between part blocks"
        if spec.layout == "row" else
        f"the parts stacked top to bottom, left-aligned, "
        f"with {gap} empty row(s) between part blocks")
    sentences = [
        f"Draw {seg_text}, as glyphs, {layout_text}.",
        "Each character is drawn in the conventional "
        "block-letter form of a fixed pixel font. Glyph cell "
        f"sizes in base pixels: {glyph_sizes}. Each glyph pixel "
        f"becomes a block {spec.scale_x} cell(s) wide and "
        f"{spec.scale_y} cell(s) tall (the horizontal and "
        "vertical scale factors); glyphs inside a part are "
        f"separated by {spec.char_spacing} glyph-pixel(s) and "
        "bottom-aligned within the part's block.",
        f"Draw on a {width} by {height} grid, x from 0 to "
        f"{width - 1} left to right, y from 0 to {height - 1} top "
        f"to bottom, using {alphabet_text}.{absent_text}",
        "The answer's composition block (the rectangle spanning "
        "the parts' glyph cells and the spacing between them, "
        "including any empty rows or columns at the edges of "
        f"glyph cells) is exactly x {answer_bbox[0]} to "
        f"{answer_bbox[2]}, y {answer_bbox[1]} to "
        f"{answer_bbox[3]}; ink need not touch all four sides of "
        "this block. Relation symbols, if any, lie outside this "
        "block; every other cell outside this block is empty, "
        "and cells inside this block not filled by glyphs are "
        "empty.",
    ]
    for i, bb in enumerate(segment_bboxes):
        sentences.append(
            f"Part {i}'s composition block is exactly x {bb[0]} "
            f"to {bb[2]}, y {bb[1]} to {bb[3]}; ink need not "
            "touch all four sides of it.")
    for rel in relations:
        if rel.kind == "between_columns":
            sentences.append(
                f"The answer sits between two symbols that touch "
                f"it: column x={answer_bbox[0] - 1} is filled with "
                f"{rel.first!r} for every row of the answer, and "
                f"column x={answer_bbox[2] + 1} is filled with "
                f"{rel.second!r} for every row of the answer.")
        elif rel.kind == "between_rows":
            sentences.append(
                f"The answer sits between two symbols that touch "
                f"it: row y={answer_bbox[1] - 1} is filled with "
                f"{rel.first!r} for every column of the answer, "
                f"and row y={answer_bbox[3] + 1} is filled with "
                f"{rel.second!r} for every column of the answer.")
        elif rel.kind == "letter_beside_symbol":
            bx, by = beside_at  # type: ignore[misc]
            sentences.append(
                f"Below the answer, the letter {rel.first!r} at "
                f"({bx + ox}, {by + oy}) sits beside the symbol "
                f"{rel.second!r} at ({bx + ox + 1}, {by + oy}), "
                f"sharing a side.")
        elif rel.kind == "parts_touching":
            sentences.append(
                f"Part {rel.part_a} and part {rel.part_b} touch: "
                f"they meet with no empty "
                f"{'column' if spec.layout == 'row' else 'row'} "
                f"between their blocks.")
        elif rel.kind == "inside_frame":
            sentences.append(
                f"The whole drawing sits inside a frame of "
                f"{rel.first!r}: the rectangle x {frame_bbox[0]} to "
                f"{frame_bbox[2]}, y {frame_bbox[1]} to "
                f"{frame_bbox[3]} has its border filled with "
                f"{rel.first!r}, with {rel.gap} empty cell(s) "
                f"between the drawing and the frame.")
    if spec.public_count:
        sentences.append(
            f"Exactly {ideal.n_filled} cells are filled in total "
            f"(answer plus relation symbols).")
    has_empty_cells = len({**content_plain, **deco_final}) < width * height
    allowed_set = {c for c in internal_by_plain if c not in absent}
    if has_empty_cells:
        allowed_set.add(empty)
    allowed_text = ", ".join(repr(c) for c in sorted(allowed_set))
    sentences.append(
        f"Answer with exactly {height} lines of exactly {width} "
        f"characters each, using only {allowed_text}. No other text.")
    prompt = " ".join(sentences)
    for row in plain_rows:
        if row.strip(empty) and len(row.strip(empty)) > 2 \
                and row in prompt:
            raise RuntimeError("axes task prompt leaks an ideal row")

    task = Task(
        task_id=f"axes-{seed}", seed=seed, width=width, height=height,
        shape_kind="irregular", symbol_mode="constrained",
        allowed_symbols=symbols, allowed_colors=(spec.color,),
        rules=rules, ideal=ideal,
        description=(f"AXES segments={[(s.script, s.text) for s in segments]} "
                     f"alphabet={alphabet.kind}/{alphabet.pattern} "
                     f"scale=({spec.scale_x},{spec.scale_y}) "
                     f"layout={spec.layout} "
                     f"relations={[r.kind for r in relations]}"),
        prompt=prompt, unique=unique, uniqueness_method=method,
        uniqueness_detail=detail, position_rule_fraction=0.0,
        global_only_unique=unique)
    axes_task = AxesTask(
        task=task, spec=spec, segments=segments,
        answer_bbox=answer_bbox, segment_bboxes=segment_bboxes,
        frame_bbox=frame_bbox, plain_ideal_rows=plain_rows,
        content_positions=frozenset(content_plain),
        decoration_cells=deco_final,
        internal_by_plain=internal_by_plain,
        plain_by_internal=plain_by_internal)
    # Self-check: the ideal must satisfy every relation checker.
    failed = [rel.kind for rel, ok in
              zip(relations, axes_task.check_relations(plain_rows))
              if not ok]
    if failed:
        raise RuntimeError(f"ideal fails its own relations: {failed}")
    return axes_task

# ---------------------------------------------------------------------------
# Seed-random axis selection + parameter-space counting
# ---------------------------------------------------------------------------

_WORDS: Dict[str, Tuple[str, ...]] = {
    "arabic": ("سلام", "كتاب", "نور", "قمر", "شمس", "باب",
               "علم", "حلم", "رسم", "قلب"),
    "latin": ("CAT", "Code", "Sun", "PLAN", "axis", "Grid",
              "wolf", "STAR", "moon", "Byte"),
    "german": ("Ähre", "Öl", "Übung", "Grün", "schön", "Füße",
               "Mädchen", "groß", "Tür", "Bär"),
    "digits": ("7", "42", "105", "2026", "99", "314", "8",
               "1234", "60", "271"),
    "punctuation": ("?", "!", "?!", "...", "+", "=", "?!?",
                    ":-)", "(*)", "/"),
}
for _script, _words in _WORDS.items():
    for _word in _words:
        for _ch in _word:
            glyph_rows_axes(_ch, _script)  # pool must be drawable

CONTENT_COMBOS: Tuple[Tuple[str, ...], ...] = (
    ("arabic",), ("latin",), ("german",), ("digits",),
    ("arabic", "german", "digits"), ("latin", "digits"),
    ("german", "digits"), ("arabic", "latin"),
    ("latin", "punctuation"), ("digits", "punctuation"),
    ("arabic", "digits"), ("german", "latin", "digits"),
)

RELATION_SETS: Tuple[Tuple[str, ...], ...] = (
    (), ("between_columns",), ("between_rows",),
    ("inside_frame",), ("letter_beside_symbol",),
    ("parts_touching",),
    ("between_columns", "inside_frame"),
    ("between_rows", "inside_frame"),
    ("parts_touching", "inside_frame"),
    ("parts_touching", "between_columns"),
    ("letter_beside_symbol", "inside_frame"),
)

_SCALE_CHOICES = (1, 2, 3)
_LAYOUTS = ("row", "column")
_DECO_NEEDED = {"between_columns": 2, "between_rows": 2,
                "inside_frame": 1, "letter_beside_symbol": 1,
                "parts_touching": 0}  # beside: 1 symbol + 1 letter


def _falling(n: int, k: int) -> int:
    out = 1
    for i in range(k):
        out *= (n - i)
    return out


def parameter_space_size() -> Dict[str, object]:
    """Combinatorial size of the bounded generator's parameter
    space: product of independent axis option counts.

    ``nominal_total`` counts sampled parameter tuples (a few
    tuples are adjusted by the generator -- e.g. parts_touching
    dropped for single-part content -- and distinct tuples can
    occasionally yield the same ideal; realised distinctness is
    measured by :func:`distinctness_battery`).
    ``lower_bound_total`` restricts to multi-part content, where
    every axis combination is valid and unadjusted, and counts
    decoration symbols conservatively (alphabet uses at most 2
    pool symbols).  The API is unbounded in scale/content, so
    the full family is infinite (lean/AxesCardinality.lean)."""
    p = len(SYMBOL_POOL)
    content = sum(_prod(len(_WORDS[s]) for s in combo)
                  for combo in CONTENT_COMBOS)
    content_multi = sum(_prod(len(_WORDS[s]) for s in combo)
                        for combo in CONTENT_COMBOS if len(combo) > 1)
    alphabet = (p                                   # one symbol
                + p * (p - 1) * 3                   # two symbol x pattern
                + p * len(LETTER_POOL) * 4)         # symbol+letter x rule
    scale = len(_SCALE_CHOICES) ** 2
    layout = len(_LAYOUTS)

    def relation_options(deco_pool: int) -> int:
        total = 0
        for rel_set in RELATION_SETS:
            need = sum(_DECO_NEEDED[k] for k in rel_set)
            options = _falling(deco_pool, need)
            if "letter_beside_symbol" in rel_set:
                options *= len(LETTER_POOL)
            total += options
        return total

    relations_nominal = relation_options(p)
    relations_lower = relation_options(p - 2)
    breakdown = {
        "content_options": content,
        "content_options_multi_part": content_multi,
        "alphabet_options": alphabet,
        "scale_options": scale,
        "layout_options": layout,
        "relation_options_nominal": relations_nominal,
        "relation_options_lower": relations_lower,
        "color_options": len(COLORS),
    }
    nominal = (content * alphabet * scale * layout
               * relations_nominal * len(COLORS))
    lower = (content_multi * alphabet * scale * layout
             * relations_lower * len(COLORS))
    return {"breakdown": breakdown,
            "nominal_total": nominal,
            "lower_bound_total": lower}


def _prod(values: Iterable[int]) -> int:
    out = 1
    for v in values:
        out *= v
    return out


def generate_axes_task(seed: int, certify: bool = True) -> AxesTask:
    """Sample every axis independently from ``seed`` (deterministic:
    same seed, same task).  Scale choices are capped so the grid
    stays measurable (width <= ~96); the API itself is unbounded."""
    rng = random.Random(seed)
    combo = rng.choice(CONTENT_COMBOS)
    segments = tuple(Segment(script, rng.choice(_WORDS[script]))
                     for script in combo)
    kind = rng.choice(("one_symbol", "two_symbol", "symbol_letter"))
    if kind == "one_symbol":
        alphabet = one_symbol(rng.choice(SYMBOL_POOL))
    elif kind == "two_symbol":
        a, b = rng.sample(SYMBOL_POOL, 2)
        alphabet = two_symbol(a, b, rng.choice(
            ("body_dot", "checker", "fg_bg")))
    else:
        alphabet = symbol_letter(
            rng.choice(SYMBOL_POOL), rng.choice(LETTER_POOL),
            rng.choice(("parity", "row", "column", "sequential")))
    layout = rng.choice(_LAYOUTS)
    # Scale cap by composed size at scale 1 (measurability only).
    probe = compose_segments(segments, layout=layout,
                             segment_gap_cells=2)
    sx_choices = [s for s in _SCALE_CHOICES if probe.width * s <= 96] \
        or [1]
    sy_choices = [s for s in _SCALE_CHOICES if probe.height * s <= 64] \
        or [1]
    scale_x = rng.choice(sx_choices)
    scale_y = rng.choice(sy_choices)
    rel_kinds = rng.choice(RELATION_SETS)
    if len(segments) < 2:
        rel_kinds = tuple(k for k in rel_kinds
                          if k != "parts_touching")
    deco_pool = [s for s in SYMBOL_POOL
                 if s not in alphabet.plain_chars
                 and s != alphabet.empty_char]
    rng.shuffle(deco_pool)
    relations: List[Relation] = []
    for rel_kind in rel_kinds:
        if rel_kind == "between_columns":
            relations.append(between_columns(deco_pool.pop(),
                                             deco_pool.pop()))
        elif rel_kind == "between_rows":
            relations.append(between_rows(deco_pool.pop(),
                                          deco_pool.pop()))
        elif rel_kind == "inside_frame":
            relations.append(inside_frame(deco_pool.pop(), gap=1))
        elif rel_kind == "letter_beside_symbol":
            letter = rng.choice([c for c in LETTER_POOL
                                 if c != alphabet.letter])
            relations.append(letter_beside_symbol(letter,
                                                  deco_pool.pop()))
        elif rel_kind == "parts_touching":
            relations.append(parts_touching(0, 1))
    spec = AxesSpec(
        segments=segments, alphabet=alphabet,
        scale_x=scale_x, scale_y=scale_y, layout=layout,
        relations=tuple(relations),
        padding=rng.randint(1, 3), color=rng.choice(COLORS))
    task = build_axes_task(spec, seed=seed, certify=False)
    if rng.random() < 0.5:
        # Force an exact grid size (same content, extra margin).
        spec.width = task.task.width + rng.randint(0, 4)
        spec.height = task.task.height + rng.randint(0, 4)
        task = build_axes_task(spec, seed=seed, certify=certify)
    elif certify:
        task = build_axes_task(spec, seed=seed, certify=True)
    return task


def axis_summary(task: AxesTask) -> Dict[str, object]:
    """The axis point a task sits at (for reporting/audits)."""
    return {
        "scripts": [s.script for s in task.segments],
        "texts": [s.text for s in task.segments],
        "alphabet_kind": task.alphabet.kind,
        "alphabet_pattern": task.alphabet.pattern,
        "alphabet_symbols": list(task.alphabet.symbols),
        "alphabet_letter": task.alphabet.letter,
        "scale_x": task.spec.scale_x,
        "scale_y": task.spec.scale_y,
        "layout": task.spec.layout,
        "relations": [r.kind for r in task.relations],
        "width": task.task.width,
        "height": task.task.height,
        "unique": task.task.unique,
    }


def distinctness_battery(n_seeds: int = 200,
                         start_seed: int = 0) -> Dict[str, object]:
    """Empirical distinctness over a seed battery: how many of
    ``n_seeds`` generated tasks have distinct prompts / ideals /
    axis points.  Uncertified builds (distinctness, not
    uniqueness, is being measured)."""
    prompts, ideals, points = set(), set(), set()
    for seed in range(start_seed, start_seed + n_seeds):
        task = generate_axes_task(seed, certify=False)
        prompts.add(task.prompt)
        ideals.add((task.task.width, task.task.height,
                    tuple(sorted((b.x, b.y, b.symbol)
                                 for b in task.ideal.filled_cells()))))
        summary = axis_summary(task)
        points.add(tuple(sorted(
            (k, tuple(v) if isinstance(v, list) else v)
            for k, v in summary.items() if k != "unique")))
    return {"n_seeds": n_seeds,
            "distinct_prompts": len(prompts),
            "distinct_ideals": len(ideals),
            "distinct_axis_points": len(points)}
