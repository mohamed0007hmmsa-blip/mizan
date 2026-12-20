"""Semantic drawing tasks: linguistic/knowledge reasoning merged
into the drawing itself (Mohamed, 2026-12-18).

A semantic task asks a question whose ANSWER must be drawn:
compute 47 + 58 and draw the result using only ``+``; draw the
Arabic letter ي (isolated form) using only ``=`` for the body and
``-`` for its two dots, on one row below the body; draw a word as
glyphs in a grid of a specified width and height, up to ~200 rows.

Construction is witness-first, like every engine family: the
answer text is composed from the canonical glyph table below into
the ideal drawing, so the ideal is correct by construction.  The
prompt states the semantic question and the public conditions
(grid size, allowed symbols, exact filled-cell count, bounding
box) -- it never states the answer.

UNIQUENESS, stated exactly (never claimed beyond certification):

* Semantic uniqueness: the question has exactly one correct
  answer text (arithmetic), and glyph composition is injective
  (distinct answer texts compose to distinct ideals -- formalised
  in ``lean/SemanticDrawing.lean``), so exactly one drawing is
  the semantically correct answer.
* Private-constraint uniqueness: ``Task.rules`` holds an
  engine-private constraint set (exclusion cover of every empty
  cell + exact counts) that pins the ideal cell for cell.
  ``propagate.prove_unique`` certifies it where feasible; the
  task is issued ``unique=True`` only when that certification
  actually ran and passed.
* The PUBLIC conditions alone (count + bounding box + symbol)
  do NOT uniquely determine the glyph -- many drawings share a
  count and a bounding box (witness in the tests and in Lean).
  They are measurement conditions, not a uniqueness proof.  The
  private rules are never shown to the model: stating them would
  spell out the answer cell by cell.  This is a deliberate,
  documented departure from the WRITE prompt invariant ("prompt
  states every rule"), because here the specification is the
  semantic question itself.

Scoring reuses ``engine.verify`` (binary verdict, content/form
scores, error rates, closeness) and adds semantic diagnostics:
the answer drawing is decoded against candidate answer ideals,
so a WRONG answer drawn perfectly is distinguished from the
RIGHT answer drawn imperfectly.

The glyph table is the engine's canonical reference: a glyph is
correct iff it matches the table at the stated scale and
position.  Arabic glyphs are isolated forms, hand-defined
bitmaps; recognisability is approximate, canonicity is exact.
"""

from __future__ import annotations

import re
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from .blocks import Block, Drawing, is_valid_token
from .program import Rule, Task, rule_params
from .propagate import prove_unique
from .verify import WriteResult, verify_answer, verify_drawing

__all__ = [
    "GLYPHS",
    "ARABIC_GLYPHS",
    "glyph_rows",
    "compose_text",
    "render_text_drawing",
    "SemanticTask",
    "SemanticResult",
    "generate_arithmetic_task",
    "generate_glyph_task",
    "generate_word_task",
    "decode_semantic",
    "leak_check",
]

# ---------------------------------------------------------------------------
# Canonical glyph table.  '#' = body ink, 'o' = dot ink (Arabic
# dots), '.' = empty.  Digits/Latin are 5x7; Arabic isolated forms
# are 7x9 (body rows, blank row, dot row(s) below/above as the
# letter requires; ي has its two dots on ONE row below the body).
# ---------------------------------------------------------------------------

_DIGITS = {
    "0": (".###.", "#...#", "#..##", "#.#.#", "##..#", "#...#", ".###."),
    "1": ("..#..", ".##..", "..#..", "..#..", "..#..", "..#..", ".###."),
    "2": (".###.", "#...#", "....#", "...#.", "..#..", ".#...", "#####"),
    "3": ("#####", "...#.", "..#..", "...#.", "....#", "#...#", ".###."),
    "4": ("...#.", "..##.", ".#.#.", "#..#.", "#####", "...#.", "...#."),
    "5": ("#####", "#....", "####.", "....#", "....#", "#...#", ".###."),
    "6": ("..#..", ".#...", "#....", "####.", "#...#", "#...#", ".###."),
    "7": ("#####", "....#", "...#.", "..#..", "..#..", "..#..", "..#.."),
    "8": (".###.", "#...#", "#...#", ".###.", "#...#", "#...#", ".###."),
    "9": (".###.", "#...#", "#...#", ".####", "....#", "...#.", "..#.."),
}

_LATIN = {
    "A": (".###.", "#...#", "#...#", "#####", "#...#", "#...#", "#...#"),
    "B": ("####.", "#...#", "#...#", "####.", "#...#", "#...#", "####."),
    "C": (".###.", "#...#", "#....", "#....", "#....", "#...#", ".###."),
    "D": ("###..", "#..#.", "#...#", "#...#", "#...#", "#..#.", "###.."),
    "E": ("#####", "#....", "#....", "####.", "#....", "#....", "#####"),
    "F": ("#####", "#....", "#....", "####.", "#....", "#....", "#...."),
    "G": (".###.", "#...#", "#....", "#.###", "#...#", "#...#", ".###."),
    "H": ("#...#", "#...#", "#...#", "#####", "#...#", "#...#", "#...#"),
    "I": (".###.", "..#..", "..#..", "..#..", "..#..", "..#..", ".###."),
    "J": ("..###", "...#.", "...#.", "...#.", "...#.", "#..#.", ".##.."),
    "K": ("#...#", "#..#.", "#.#..", "##...", "#.#..", "#..#.", "#...#"),
    "L": ("#....", "#....", "#....", "#....", "#....", "#....", "#####"),
    "M": ("#...#", "##.##", "#.#.#", "#.#.#", "#...#", "#...#", "#...#"),
    "N": ("#...#", "##..#", "#.#.#", "#..##", "#...#", "#...#", "#...#"),
    "O": (".###.", "#...#", "#...#", "#...#", "#...#", "#...#", ".###."),
    "P": ("####.", "#...#", "#...#", "####.", "#....", "#....", "#...."),
    "Q": (".###.", "#...#", "#...#", "#...#", "#.#.#", "#..#.", ".##.#"),
    "R": ("####.", "#...#", "#...#", "####.", "#.#..", "#..#.", "#...#"),
    "S": (".####", "#....", "#....", ".###.", "....#", "....#", "####."),
    "T": ("#####", "..#..", "..#..", "..#..", "..#..", "..#..", "..#.."),
    "U": ("#...#", "#...#", "#...#", "#...#", "#...#", "#...#", ".###."),
    "V": ("#...#", "#...#", "#...#", "#...#", "#...#", ".#.#.", "..#.."),
    "W": ("#...#", "#...#", "#...#", "#.#.#", "#.#.#", "##.##", "#...#"),
    "X": ("#...#", ".#.#.", "..#..", "..#..", "..#..", ".#.#.", "#...#"),
    "Y": ("#...#", "#...#", ".#.#.", "..#..", "..#..", "..#..", "..#.."),
    "Z": ("#####", "....#", "...#.", "..#..", ".#...", "#....", "#####"),
    " ": (".....", ".....", ".....", ".....", ".....", ".....", "....."),
    "-": (".....", ".....", ".....", "#####", ".....", ".....", "....."),
    "+": (".....", "..#..", "..#..", "#####", "..#..", "..#..", "....."),
}

# Arabic isolated forms, 7 wide x 9 tall.  Dots are 'o' ink.
_ARABIC = {
    "ا": ("...#...", "...#...", "...#...", "...#...",
          "...#...", "...#...", "...#...", "..##...", "......."),
    "ب": (".......", ".......", ".......", "#.....#",
          "#.....#", ".#...#.", "..###..", ".......", "...o..."),
    "ت": ("..o.o..", ".......", ".......", "#.....#",
          "#.....#", ".#...#.", "..###..", ".......", "......."),
    "ث": ("..o.o..", "...o...", ".......", "#.....#",
          "#.....#", ".#...#.", "..###..", ".......", "......."),
    "ج": (".......", "..###..", ".#...#.", "......#",
          ".....#.", "....#..", "...#...", "..#....", "...o..."),
    "ح": (".......", "..###..", ".#...#.", "......#",
          ".....#.", "....#..", "...#...", "..#....", "......."),
    "د": (".......", "....##.", "...#..#", "..#...#",
          ".#....#", "#.....#", "##....#", ".......", "......."),
    "ر": (".......", "......#", ".....#.", "....#..",
          "...#...", "..#....", ".#.....", "#......", "......."),
    "س": (".......", ".......", "#.#.#..", "#.#.#..",
          "#.#.#.#", "#####.#", "....###", ".......", "......."),
    "ش": ("..o.o..", "...o...", "#.#.#..", "#.#.#..",
          "#.#.#.#", "#####.#", "....###", ".......", "......."),
    "ص": (".......", "..###..", ".#...#.", "..###..",
          ".#.....", "#......", "#######", ".......", "......."),
    "ط": ("...#...", "...#...", "..###..", ".#...#.",
          "..###..", ".#.....", "#######", ".......", "......."),
    "ع": (".......", "...##..", "..#..#.", "...##..",
          "..#....", ".#.....", "#......", ".#####.", "......."),
    "ف": ("...o...", ".......", "..###..", ".#...#.",
          "..###.#", "......#", "#######", ".......", "......."),
    "ق": ("..o.o..", ".......", "..###..", ".#...#.",
          "..###..", "#.....#", "#.....#", ".#...#.", "..###.."),
    "ك": ("......#", "......#", ".....##", "....#.#",
          "...#..#", "..#...#", ".#....#", "#######", "......."),
    "ل": ("......#", "......#", "......#", "......#",
          "......#", "#.....#", "#.....#", ".#####.", "......."),
    "م": (".......", "..###..", ".#...#.", "..###..",
          "...#...", "...#...", "...#...", "..#....", ".#....."),
    "ن": (".......", "#.....#", "#.....#", "#..o..#",
          "#.....#", ".#...#.", "..###..", ".......", "......."),
    "ه": (".......", "..###..", ".#...#.", "#.....#",
          "#.....#", ".#...#.", "..###..", ".......", "......."),
    "و": (".......", "..###..", ".#...#.", "..###..",
          "....#..", "...#...", "..#....", ".#.....", "......."),
    "ي": ("......#", "......#", "#.....#", "#.....#",
          "#.....#", ".#...#.", "..###..", ".......", "..o.o.."),
}

GLYPHS: Dict[str, Tuple[str, ...]] = {**_DIGITS, **_LATIN, **_ARABIC}
ARABIC_GLYPHS: Tuple[str, ...] = tuple(_ARABIC)


def _validate_glyph_table() -> None:
    for ch, rows in GLYPHS.items():
        widths = {len(r) for r in rows}
        assert len(widths) == 1, (ch, rows)
        assert all(set(r) <= set("#o.") for r in rows), (ch, rows)
        assert any("#" in r for r in rows) or ch == " ", ch


_validate_glyph_table()


#: Plain-grid characters that are canonical-text delimiters cannot
#: be engine symbol tokens; they map to internal aliases.  The
#: model-facing plain grid still uses the literal character
#: (Mohamed's ي example draws with '=' and '-').
_PLAIN_ALIASES = {"=": "eq", ",": "comma", ":": "colon",
                  ";": "semi", "|": "pipe"}


def _internal_token(plain: str) -> str:
    if is_valid_token(plain):
        return plain
    if plain in _PLAIN_ALIASES:
        return _PLAIN_ALIASES[plain]
    raise ValueError(f"symbol {plain!r} cannot be an engine token")


def glyph_rows(ch: str) -> Tuple[str, ...]:
    """Canonical bitmap rows for one character.  Raises KeyError
    for a character with no canonical glyph -- never substitutes."""
    try:
        return GLYPHS[ch]
    except KeyError:
        raise KeyError(f"no canonical glyph for {ch!r}") from None


def _is_arabic(text: str) -> bool:
    return any(ch in _ARABIC for ch in text)


def _spell_number(n: int) -> str:
    """English number words, mirroring Rust ``spell_number`` so
    prompt conventions introduce no standalone digit that could
    collide with an arithmetic answer in ``leak_check``."""
    ones = ("zero", "one", "two", "three", "four", "five", "six",
            "seven", "eight", "nine", "ten", "eleven", "twelve",
            "thirteen", "fourteen", "fifteen", "sixteen",
            "seventeen", "eighteen", "nineteen")
    tens = ("", "", "twenty", "thirty", "forty", "fifty", "sixty",
            "seventy", "eighty", "ninety")

    def under_thousand(v: int) -> str:
        parts = []
        if v >= 100:
            parts.append(f"{ones[v // 100]} hundred")
        rest = v % 100
        if rest >= 20:
            if rest % 10 == 0:
                parts.append(tens[rest // 10])
            else:
                parts.append(f"{tens[rest // 10]}-{ones[rest % 10]}")
        elif rest > 0:
            parts.append(ones[rest])
        return " ".join(parts)

    if n < 20:
        return ones[n]
    parts = []
    rest = n
    for value, name in ((1_000_000_000, "billion"),
                        (1_000_000, "million"), (1_000, "thousand")):
        if rest >= value:
            parts.append(f"{under_thousand(rest // value)} {name}")
            rest %= value
    if rest > 0:
        parts.append(under_thousand(rest))
    return " ".join(parts)


def _answer_has_dot_ink(answer_text: str) -> bool:
    return any(
        ch in GLYPHS and any("o" in row for row in GLYPHS[ch])
        for ch in answer_text)


def compose_text(text: str, scale: int = 1,
                 spacing: int = 1) -> Tuple[Dict[Tuple[int, int], str],
                                             int, int]:
    """Compose answer text into ink cells at integer scale.

    Returns ``(cells, width, height)`` where cells maps (x, y) to
    ink class ('#' body or 'o' dot), in glyph-pixel units scaled
    by ``scale`` (each glyph pixel becomes a scale x scale block).
    Arabic text is laid out right-to-left (first character at the
    right); glyphs themselves are never mirrored.  Characters of
    different glyph heights are bottom-aligned.
    """
    if not text:
        raise ValueError("cannot compose empty text")
    if scale < 1 or spacing < 0:
        raise ValueError("scale >= 1 and spacing >= 0 required")
    chars = list(text)
    rows_list = [glyph_rows(ch) for ch in chars]
    height_px = max(len(r) for r in rows_list)
    widths = [len(r[0]) for r in rows_list]
    width_px = sum(widths) + spacing * (len(chars) - 1)
    order = list(range(len(chars)))
    if _is_arabic(text):
        order.reverse()
    cells: Dict[Tuple[int, int], str] = {}
    x_px = 0
    for idx in order:
        rows = rows_list[idx]
        y_off = height_px - len(rows)
        for gy, row in enumerate(rows):
            for gx, ink in enumerate(row):
                if ink == ".":
                    continue
                for dy in range(scale):
                    for dx in range(scale):
                        cells[((x_px + gx) * scale + dx,
                               (y_off + gy) * scale + dy)] = ink
        x_px += widths[idx] + spacing
    return cells, width_px * scale, height_px * scale


def render_text_drawing(text: str, width: int, height: int,
                        scale: int = 1, symbol: str = "+",
                        dot_symbol: Optional[str] = None,
                        color: str = "red",
                        spacing: int = 1,
                        origin: Optional[Tuple[int, int]] = None
                        ) -> Tuple[Drawing,
                                   Tuple[int, int, int, int]]:
    """Ideal drawing of ``text`` centred in a width x height grid
    (or at an explicit composition-block ``origin``).

    Returns ``(drawing, bbox)`` with bbox = (x0, y0, x1, y1)
    inclusive bounds of the composed glyph block.  Raises
    ValueError if the composed text does not fit -- never clips.
    """
    cells, cw, ch = compose_text(text, scale=scale, spacing=spacing)
    if cw > width or ch > height:
        raise ValueError(
            f"text {text!r} at scale {scale} needs {cw}x{ch}, "
            f"grid is {width}x{height}")
    if origin is None:
        ox, oy = (width - cw) // 2, (height - ch) // 2
    else:
        ox, oy = origin
        if ox < 0 or oy < 0 or ox + cw > width or oy + ch > height:
            raise ValueError(
                f"origin {origin} does not keep {cw}x{ch} block "
                f"inside {width}x{height} grid")
    blocks = []
    for (x, y), ink in cells.items():
        sym = symbol if ink == "#" else (dot_symbol or symbol)
        blocks.append(Block(x=ox + x, y=oy + y, color=color, symbol=sym))
    drawing = Drawing.from_cells(width, height, blocks)
    return drawing, (ox, oy, ox + cw - 1, oy + ch - 1)


# ---------------------------------------------------------------------------
# Private constraint set + certification
# ---------------------------------------------------------------------------

def _exclusion_cover(filled: set, width: int,
                     height: int) -> List[Rule]:
    """Exclusion rectangles covering exactly the empty cells:
    per-column empty intervals, adjacent columns with identical
    interval sets merged.  O(width + shape) rules."""
    comp: Dict[int, Tuple[Tuple[int, int], ...]] = {}
    for x in range(width):
        intervals: List[List[int]] = []
        for y in range(height):
            if (x, y) in filled:
                continue
            if intervals and y == intervals[-1][1] + 1:
                intervals[-1][1] = y
            else:
                intervals.append([y, y])
        comp[x] = tuple((a, b) for a, b in intervals)
    rules: List[Rule] = []
    x = 0
    while x < width:
        x1 = x
        while x1 + 1 < width and comp[x1 + 1] == comp[x]:
            x1 += 1
        for (y0, y1) in comp[x]:
            rules.append(Rule("exclusion", rule_params(
                "exclusion", x0=str(x), y0=str(y0),
                x1=str(x1), y1=str(y1))))
        x = x1 + 1
    return rules


def _private_rules(ideal: Drawing, color: str) -> Tuple[Rule, ...]:
    """Engine-private constraints pinning the ideal exactly:
    exclusion cover of all empty cells + equal division on colour
    (pins total filled and colour) + exact count per symbol.
    Never shown to the model (would spell out the answer)."""
    filled = {(b.x, b.y) for b in ideal.filled_cells()}
    rules = _exclusion_cover(filled, ideal.width, ideal.height)
    rules.append(Rule("equal_division", rule_params(
        "equal_division", target="color", values=color,
        each=str(ideal.n_filled))))
    for sym in ideal.symbols_used():
        rules.append(Rule("count", rule_params(
            "count", target="symbol", value=sym,
            n=str(ideal.count_by_symbol(sym)), op="==")))
    # With two symbols (body + dots) counts alone do not force
    # which remaining cells take which symbol, and propagation
    # stalls.  Pin the minority symbol's cells by position
    # (private rules, never shown); the majority symbol is then
    # forced by exclusion + total + counts.
    used = ideal.symbols_used()
    if len(used) > 1:
        minority = min(used, key=ideal.count_by_symbol)
        for b in ideal.filled_cells():
            if b.symbol == minority:
                rules.append(Rule("position", rule_params(
                    "position", x=str(b.x), y=str(b.y),
                    color=b.color, symbol=b.symbol)))
    return tuple(rules)


# ---------------------------------------------------------------------------
# Semantic task
# ---------------------------------------------------------------------------

@dataclass
class SemanticResult:
    """Semantic diagnostics alongside the engine WriteResult."""
    write: WriteResult
    classification: str          # see verify_semantic_answer
    decoded_text: Optional[str]  # nearest candidate answer, if any
    decode_distance: Optional[int]  # cell diffs to that candidate
    semantic_correct: bool       # decoded answer == correct answer
    form_issues: List[str] = field(default_factory=list)

    def to_dict(self) -> Dict[str, object]:
        return {
            "classification": self.classification,
            "decoded_text": self.decoded_text,
            "decode_distance": self.decode_distance,
            "semantic_correct": self.semantic_correct,
            "form_issues": list(self.form_issues),
            "write": self.write.to_dict(),
        }


@dataclass
class SemanticTask:
    """One semantic drawing task: engine Task + semantic spec.

    ``answer_text`` and ``candidates`` are engine-private (the
    answer and the decode candidate set); ``prompt`` is the only
    text a model sees, and it never states the answer.
    """
    task: Task
    kind: str                    # "arithmetic" | "glyph" | "word"
    question: str
    answer_text: str
    candidates: Tuple[str, ...]
    symbol: str                  # plain-grid character
    dot_symbol: Optional[str]    # plain-grid character
    color: str
    scale: int
    bbox: Tuple[int, int, int, int]
    public_count: bool = True
    internal_symbol: str = ""
    internal_dot: Optional[str] = None

    @property
    def prompt(self) -> str:
        return self.task.prompt

    @property
    def ideal(self) -> Drawing:
        return self.task.ideal

    def candidate_ideal(self, text: str) -> Drawing:
        # Anchor at this task's composition-block origin
        # (nonzero seed places off-centre), clamped for wider
        # candidates; answer text reproduces ideal exactly.
        try:
            _, cw, ch = compose_text(text, scale=self.scale)
            origin = (min(self.bbox[0], self.task.width - cw),
                      min(self.bbox[1], self.task.height - ch)) \
                if cw <= self.task.width and ch <= self.task.height \
                else None
        except ValueError:
            origin = None
        drawing, _ = render_text_drawing(
            text, self.task.width, self.task.height,
            scale=self.scale, symbol=self.internal_symbol,
            dot_symbol=self.internal_dot, color=self.color,
            origin=origin)
        return drawing

    def verify_semantic_answer(self, answer: str) -> SemanticResult:
        """Score a plain-grid answer: ``height`` lines of ``width``
        characters, filled symbol char(s), '.' empty.

        Classification separates semantic from drawing quality:
        ``correct-perfect`` (is the ideal), ``correct-imperfect``
        (decodes to the right answer, cells imperfect),
        ``wrong-perfect`` (exactly some other candidate's ideal:
        right drawing, wrong answer), ``wrong-imperfect``,
        ``undecodable`` (no candidate within reach / tie).
        """
        width, height = self.task.width, self.task.height
        lines = [ln.rstrip("\n") for ln in answer.strip("\n").split("\n")]
        issues: List[str] = []
        if len(lines) != height:
            issues.append(f"answer has {len(lines)} lines, "
                          f"expected {height}")
        # Dot symbol promised only with real dot ink in ideal;
        # unknown/unpromised cells kept under sentinel/distinct
        # token so extra ink counts content+form (mirrors Rust).
        dot_promised = bool(
            self.dot_symbol and self.internal_dot
            and self.dot_symbol != self.symbol
            and self.internal_dot != self.internal_symbol
            and _answer_has_dot_ink(self.answer_text)
            and any(b.symbol == self.internal_dot
                    for b in self.ideal.filled_cells()))
        reserved = {self.internal_symbol, self.internal_dot} | {
            b.symbol for b in self.ideal.filled_cells()}
        unknown_token = "unknown-symbol"
        while unknown_token in reserved:
            unknown_token += "x"
        dot_token = self.internal_dot or "missing-dot-symbol"
        while dot_token in reserved - {self.internal_dot}:
            dot_token += "x"
        blocks: List[Block] = []
        for y, line in enumerate(lines[:height]):
            if len(line) != width:
                issues.append(f"line {y} has {len(line)} cells, "
                              f"expected {width}")
            for x, ch in enumerate(line[:width]):
                if ch == ".":
                    continue
                is_body = ch == self.symbol
                is_dot = (not is_body and self.dot_symbol is not None
                          and ch == self.dot_symbol)
                if not is_body and not is_dot:
                    issues.append(f"line {y} cell {x}: symbol {ch!r} "
                                  f"not allowed")
                    blocks.append(Block(x=x, y=y, color=self.color,
                                        symbol=unknown_token))
                    continue
                if is_dot and not dot_promised:
                    issues.append(f"line {y} cell {x}: symbol {ch!r} "
                                  f"not allowed")
                token = self.internal_symbol if is_body else dot_token
                blocks.append(Block(x=x, y=y, color=self.color,
                                    symbol=token))
        drawing = Drawing.from_cells(width, height, blocks)
        write = verify_drawing(self.task, drawing)
        if issues:
            write.verdict = 0.0
            write.result = 0.0
            write.form_issues = issues + list(write.form_issues)
            write.form_issue_count = len(write.form_issues)
            write.form_score = max(
                0.0, 1.0 - len(issues) / max(1, height))
        decoded, distance = decode_semantic(self, drawing)
        semantic_correct = decoded == self.answer_text
        if drawing == self.ideal and not issues:
            classification = "correct-perfect"
        elif decoded is None:
            classification = "undecodable"
        elif semantic_correct:
            classification = "correct-imperfect"
        elif distance == 0:
            classification = "wrong-perfect"
        else:
            classification = "wrong-imperfect"
        return SemanticResult(
            write=write, classification=classification,
            decoded_text=decoded, decode_distance=distance,
            semantic_correct=semantic_correct, form_issues=issues)


def decode_semantic(sem: SemanticTask,
                    drawing: Drawing) -> Tuple[Optional[str],
                                                Optional[int]]:
    """Nearest candidate answer ideal by cell difference.

    Returns (text, distance), or (None, distance) on a tie or when
    the nearest candidate is farther than half the ideal's filled
    count (too far to attribute intent)."""
    def diff(a: Drawing, b: Drawing) -> int:
        return sum(1 for y in range(a.height) for x in range(a.width)
                   if a.cells[y][x] != b.cells[y][x])

    scored = []
    for text in sem.candidates:
        try:
            cand = sem.candidate_ideal(text)
        except ValueError:
            continue
        scored.append((diff(drawing, cand), text))
    if not scored:
        return None, None
    scored.sort()
    best_dist, best_text = scored[0]
    if len(scored) > 1 and scored[1][0] == best_dist \
            and scored[1][1] != best_text:
        return None, best_dist
    if best_dist > max(4, sem.ideal.n_filled // 2):
        return None, best_dist
    return best_text, best_dist


def leak_check(sem: SemanticTask) -> List[str]:
    """Prompt leak audit: the answer must not appear in the prompt
    (arithmetic: as a standalone number; glyph/word tasks name the
    letter/word to draw, which is the question, not a leak -- the
    bitmap is never stated).  Returns leak descriptions, [] clean.
    """
    leaks = []
    prompt = sem.prompt
    if sem.kind == "arithmetic":
        if re.search(rf"(?<!\d){re.escape(sem.answer_text)}(?!\d)",
                     prompt):
            leaks.append(f"answer {sem.answer_text!r} appears in prompt")
    # No ideal row (plain-grid rendering) may appear in the prompt.
    for row in _plain_rows(sem):
        if row.strip(".") and row in prompt:
            leaks.append("ideal row appears in prompt")
            break
    return leaks


def _plain_rows(sem: SemanticTask) -> Tuple[str, ...]:
    rows = []
    reverse = {sem.internal_symbol: sem.symbol}
    if sem.internal_dot and sem.dot_symbol:
        reverse[sem.internal_dot] = sem.dot_symbol
    for row in sem.ideal.cells:
        rows.append("".join(reverse.get(b.symbol, b.symbol)
                            if b is not None else "."
                            for b in row))
    return tuple(rows)


# ---------------------------------------------------------------------------
# Generators
# ---------------------------------------------------------------------------

def _placement_origin(kind: str, answer_text: str, width: int,
                      height: int, scale: int, symbol: str,
                      dot_symbol: Optional[str], color: str,
                      seed: int) -> Optional[Tuple[int, int]]:
    """Seeded composition-block origin, mirroring Rust.

    Seed 0 = centred canonical task.  Nonzero seed selects an
    origin hashed from seed+parameters (SplitMix64 mixing,
    multiply-high index); arithmetic origins whose block
    coordinates would state the answer are excluded.  Seed
    itself never appears in prompt.
    """
    if seed == 0:
        return None
    try:
        _, cw, ch = compose_text(answer_text, scale=scale)
    except (ValueError, KeyError):
        return None
    if cw > width or ch > height:
        return None
    answer_value = None
    if kind == "arithmetic":
        try:
            answer_value = int(answer_text)
        except ValueError:
            answer_value = None
    origins = []
    for oy in range(height - ch + 1):
        for ox in range(width - cw + 1):
            if answer_value is not None and answer_value in (
                    ox, oy, ox + cw - 1, oy + ch - 1):
                continue
            origins.append((ox, oy))
    if not origins:
        return None
    mask = (1 << 64) - 1
    z = (seed & mask) ^ 0x73656D616E746963
    def mix(data: bytes) -> None:
        nonlocal z
        for b in data:
            z = ((z ^ b) * 0x9E3779B97F4A7C15) & mask
            z ^= z >> 29
    mix(kind.encode())
    mix(answer_text.encode())
    mix(symbol.encode())
    mix((dot_symbol or "").encode())
    mix(color.encode())
    for n in (width, height, scale):
        mix((n & mask).to_bytes(8, "little"))
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask
    z ^= z >> 31
    idx = (z * len(origins)) >> 64
    return origins[idx]


def _build_semantic_task(*, kind: str, question: str, answer_text: str,
                         candidates: Sequence[str], width: int,
                         height: int, scale: int, symbol: str,
                         dot_symbol: Optional[str], color: str,
                         seed: int, public_count: bool,
                         certify: bool,
                         extra_prompt: str = "") -> SemanticTask:
    internal_symbol = _internal_token(symbol)
    internal_dot = _internal_token(dot_symbol) if dot_symbol else None
    origin = _placement_origin(
        kind, answer_text, width, height, scale, symbol,
        dot_symbol, color, seed)
    ideal, bbox = render_text_drawing(
        answer_text, width, height, scale=scale,
        symbol=internal_symbol, dot_symbol=internal_dot, color=color,
        origin=origin)
    if ideal.n_filled == 0:
        raise ValueError(
            f"answer {answer_text!r} draws no ink: a semantic "
            "task needs a non-empty ideal drawing")
    rules = _private_rules(ideal, color)
    symbols = tuple(sorted({internal_symbol} |
                           ({internal_dot} if internal_dot else set())))
    # Certification: propagation over the private constraints.
    unique, method = False, "semantic-construction"
    detail = ("ideal correct by construction; semantic uniqueness "
              "by answer uniqueness + glyph injectivity; private "
              "constraints pin the ideal; public conditions alone "
              "do not (see module docstring)")
    if certify:
        t0 = time.time()
        result = prove_unique(rules, ideal, width, height,
                              [color], list(symbols))
        if result.status == "proven":
            unique = True
            method = "propagation(private-constraints)"
            detail += (f"; prove_unique certified in "
                       f"{time.time() - t0:.2f}s")
        else:
            detail += (f"; prove_unique status={result.status} "
                       f"(not certified at this size)")
    x0, y0, x1, y1 = bbox
    # Prompt-only fairness fix mirrored from Rust (2026-12-20):
    # a dot symbol is promised only when the answer really has
    # dot ink and a distinct dot symbol is configured; merged
    # dots and no-dot drawings are stated literally.  The
    # composition block may include empty edge rows/columns, so
    # it is not called an ink bounding box.
    has_dot_ink = _answer_has_dot_ink(answer_text)
    distinct_dot = (dot_symbol if dot_symbol and has_dot_ink
                    and dot_symbol != symbol else None)
    if distinct_dot:
        sym_text = (f"only the symbol {symbol!r} for the body "
                    f"and {distinct_dot!r} for dots")
        dot_sentence = None
    else:
        sym_text = f"only the symbol {symbol!r}"
        if has_dot_ink:
            dot_sentence = (
                "The glyphs' dot cells are drawn with the same "
                f"symbol {symbol!r} as the body and are not "
                "distinguished from body cells.")
        else:
            dot_sentence = "There are no dot cells in this drawing."
    has_arabic = _is_arabic(answer_text)
    has_non_arabic = any(ch not in _ARABIC for ch in answer_text)
    if has_arabic and has_non_arabic:
        cell_sizes = ("Arabic glyph cells are seven base pixels "
                      "wide by nine tall and other glyph cells are "
                      "five base pixels wide by seven tall")
    elif has_arabic:
        cell_sizes = "each glyph cell is seven base pixels wide by nine tall"
    else:
        cell_sizes = "each glyph cell is five base pixels wide by seven tall"
    if has_arabic:
        direction = ("Arabic letters are drawn in their isolated "
                     "forms, characters are laid out right to left "
                     "(the first character is rightmost), and "
                     "glyphs are not mirrored")
    else:
        direction = ("characters are laid out left to right "
                     "(the first character is leftmost)")
    scale_word = _spell_number(scale)
    conventions = (
        "Glyph conventions: each character is drawn in the "
        "conventional block-letter form of a fixed pixel font; "
        f"{cell_sizes}; the scale factor is {scale_word}, so each "
        f"base pixel becomes a {scale_word} by {scale_word} block "
        "of cells; adjacent glyph cells, when there is more than "
        "one character, are separated by exactly one blank "
        "base-pixel column (scaled with the glyphs), and glyph "
        "cells are bottom-aligned within the composition block; "
        f"{direction}.")
    sentences = [
        question,
        f"Draw your answer on a {width} by {height} grid, "
        f"x from 0 to {width - 1} left to right, "
        f"y from 0 to {height - 1} top to bottom, using {sym_text}.",
    ]
    if dot_sentence:
        sentences.append(dot_sentence)
    sentences.append(
        "The composition block (the rectangle occupied by the "
        "glyph cells, including any empty rows or columns at "
        f"the edges of glyph cells) is exactly x {x0} to {x1}, "
        f"y {y0} to {y1}; ink need not touch all four sides of "
        "this block, and every cell outside it is empty.")
    sentences.append(conventions)
    if public_count:
        sentences.append(
            f"Exactly {ideal.n_filled} cells are filled.")
    if extra_prompt:
        sentences.append(extra_prompt)
    if distinct_dot:
        sentences.append(
            f"Answer with exactly {height} lines of exactly {width} "
            f"characters each: {symbol!r} where a body cell is filled, "
            f"{distinct_dot!r} where a dot cell is filled, '.' where a cell is empty. No other text.")
    else:
        sentences.append(
            f"Answer with exactly {height} lines of exactly {width} "
            f"characters each: {symbol!r} where a cell is filled, "
            "'.' where it is empty. No other text.")
    prompt = " ".join(sentences)
    task = Task(
        task_id=f"semantic-{kind}-{seed}",
        seed=seed, width=width, height=height,
        shape_kind="irregular", symbol_mode="constrained",
        allowed_symbols=symbols, allowed_colors=(color,),
        rules=rules, ideal=ideal,
        description=f"SEMANTIC {kind} answer={answer_text!r} "
                    f"scale={scale} bbox={bbox}",
        prompt=prompt, unique=unique,
        uniqueness_method=method, uniqueness_detail=detail,
        position_rule_fraction=0.0,
        global_only_unique=unique)
    sem = SemanticTask(
        task=task, kind=kind, question=question,
        answer_text=answer_text, candidates=tuple(candidates),
        symbol=symbol, dot_symbol=dot_symbol,
        internal_symbol=internal_symbol, internal_dot=internal_dot,
        color=color, scale=scale, bbox=bbox,
        public_count=public_count)
    leaks = leak_check(sem)
    if leaks:
        raise RuntimeError(f"semantic task leaks: {leaks}")
    return sem


def _fit_grid(text: str, scale: int, width: Optional[int],
              height: Optional[int], padding: int) -> Tuple[int, int]:
    _, cw, ch = compose_text(text, scale=scale)
    w = width if width is not None else cw + 2 * padding
    h = height if height is not None else ch + 2 * padding
    return w, h


def generate_arithmetic_task(a: int, b: int, op: str = "+",
                             symbol: str = "+", color: str = "red",
                             scale: int = 2,
                             width: Optional[int] = None,
                             height: Optional[int] = None,
                             padding: int = 2, seed: int = 0,
                             public_count: bool = True,
                             certify: bool = True) -> SemanticTask:
    """Compute a (op) b, draw the result with only ``symbol``.

    The prompt never states the result.  Decode candidates are
    nearby values, so a perfectly drawn wrong result is classified
    wrong-perfect, not confused with a drawing slip."""
    ops = {"+": a + b, "-": a - b, "*": a * b}
    if op not in ops:
        raise ValueError(f"unsupported op {op!r} (use +, -, *)")
    result = ops[op]
    if result < 0:
        raise ValueError("negative results need a minus glyph task; "
                         "choose operands with a non-negative result")
    answer = str(result)
    w, h = _fit_grid(answer, scale, width, height, padding)
    cand_values = {result + d for d in range(-12, 13)
                   if result + d >= 0}
    # Same-width digit neighbours matter most for decoding.
    candidates = sorted({str(v) for v in cand_values} | {answer},
                        key=lambda s: (len(s), s))
    return _build_semantic_task(
        kind="arithmetic",
        question=f"Compute {a} {op} {b}. Draw the result.",
        answer_text=answer, candidates=candidates,
        width=w, height=h, scale=scale, symbol=symbol,
        dot_symbol=None, color=color, seed=seed,
        public_count=public_count, certify=certify)


def generate_glyph_task(ch: str, symbol: str = "=",
                        dot_symbol: Optional[str] = "-",
                        color: str = "red", scale: int = 3,
                        width: Optional[int] = None,
                        height: Optional[int] = None,
                        padding: int = 2, seed: int = 0,
                        public_count: bool = True,
                        certify: bool = True) -> SemanticTask:
    """Draw one letter (e.g. Arabic ي isolated) with body/dot
    symbols.  Candidates are the other glyphs of the same script,
    so drawing the wrong letter perfectly is wrong-perfect."""
    glyph_rows(ch)  # raises for unknown glyph
    script = ARABIC_GLYPHS if ch in _ARABIC else tuple(
        c for c in GLYPHS if c.isalpha() and c not in _ARABIC)
    name = (f"the Arabic letter {ch!r} in its isolated form"
            if ch in _ARABIC else f"the letter {ch!r}")
    extra = ""
    if ch == "ي":
        extra = ("The letter's two dots sit below the body, side "
                 "by side on a single row." if scale == 1 else
                 f"The letter's two dots sit below the body, side by side; at this scale each dot is a {scale} by {scale} block, so the dot ink spans {scale} rows.")
    w, h = _fit_grid(ch, scale, width, height, padding)
    return _build_semantic_task(
        kind="glyph", question=f"Draw {name}.",
        answer_text=ch, candidates=script,
        width=w, height=h, scale=scale, symbol=symbol,
        dot_symbol=dot_symbol, color=color, seed=seed,
        public_count=public_count, certify=certify,
        extra_prompt=extra)


def generate_word_task(word: str, symbol: str = "#",
                       dot_symbol: Optional[str] = None,
                       color: str = "red", scale: int = 2,
                       width: Optional[int] = None,
                       height: Optional[int] = None,
                       padding: int = 2, seed: int = 0,
                       public_count: bool = True,
                       certify: bool = True) -> SemanticTask:
    """Draw a word/number string as composed glyphs in a grid of
    the specified size (height up to ~200 rows via scale/height).
    The word is the question; its bitmap is never stated."""
    if not word:
        raise ValueError("empty word")
    for ch in word:
        glyph_rows(ch)
    w, h = _fit_grid(word, scale, width, height, padding)
    return _build_semantic_task(
        kind="word", question=f"Draw the text {word!r} as glyphs.",
        answer_text=word, candidates=(word,),
        width=w, height=h, scale=scale, symbol=symbol,
        dot_symbol=dot_symbol, color=color, seed=seed,
        public_count=public_count, certify=certify)
