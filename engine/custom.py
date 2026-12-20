"""Custom-question input: ANY external question with a known
correct answer, converted to a symbol-drawing task
(Mohamed, 2026-12-18, radical generalization).

The seeded random generators are unchanged.  This module is the
external-input door: a caller supplies a question and its known
correct answer (JSON, see ``research/custom-question-format.md``);
the engine encodes the answer as glyphs (``engine.semantic``
canonical table, extended here with punctuation), builds ONE
joint composition in one grid, and scores drawings with the
existing ``engine.verify`` + semantic classification machinery.

Answers may be a single number / letter / word / free text
(space-separated words, explicit newlines for lines), or a
MULTI-PART answer: ``parts`` is a list of part answers with
spatial relations (below / above / right / left of the previous
part) and optional semantic ``role`` labels.  Parts are composed
jointly in one grid with one bounding box, one filled count, one
private constraint set and one verdict -- joint verification of
the whole, never separate tasks.  Per-part cell diagnostics are
reported alongside, never instead of, the joint verdict.

UNIQUENESS, stated exactly (same ladder as ``engine.semantic``):

* Semantic uniqueness: the caller asserts exactly one correct
  answer; glyph composition is injective on normalized answers
  (ambiguous encodings -- answer encoding identically to a
  candidate, duplicate candidates -- are REJECTED at input), so
  exactly one drawing is the semantically correct answer.
* Private-constraint uniqueness: ``Task.rules`` holds the same
  engine-private constraint set as semantic tasks (exclusion
  cover of every empty cell + exact counts + minority-symbol
  pinning), certified per task by ``propagate.prove_unique``;
  ``unique=True`` only when that certification ran and passed.
  Private rules are never shown to the model.
* The PUBLIC conditions alone (count + bounding box + symbol)
  do NOT uniquely determine the drawing and are never claimed
  to (witness in tests, refutation in
  ``lean/CustomQuestions.lean``).

LEAK RULE (documented, enforced): the answer must not appear in
the question -- case-insensitive substring for word / free_text
(each part, for multi-part), standalone token for number and
letter -- unless ``allow_answer_in_question=true`` is set
explicitly (e.g. multiple-choice recognition; the task is then
flagged ``leak_allowed`` and is a weaker measurement).  The
generated prompt boilerplate is audited the same way; if the
answer word collides with the instruction wording, a compact
coded prompt is used instead of leaking.  Metadata numbers
(grid size, bounding box, filled count) that would coincide
with a numeric answer are avoided by adjusting auto grid
padding/offset where possible, and rejected with an actionable
error where not (explicit grid equal to the answer, or filled
count equal to the answer with ``public_count`` on).

NORMALIZATION (encoding is injective on normalized forms;
duplicates after normalization are rejected): Latin letters are
upper-cased (glyph table is uppercase); numbers lose a leading
``+``, leading zeros and trailing fractional zeros (``-0``
becomes ``0``); free text collapses runs of spaces/tabs to one
space per line and keeps explicit newlines as lines.  Arabic
tokens are laid out right-to-left internally (isolated glyph
forms); a token mixing Arabic with Latin letters or digits is
rejected as direction-ambiguous -- separate such pieces with
spaces, lines, or parts.  A mixed line lays its tokens out
left-to-right in logical order (no full bidi algorithm);
separate Arabic and Latin by line or part for clean layout.
Characters with no glyph are rejected and listed, never
substituted.
"""

from __future__ import annotations

import hashlib
import json
import re
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple, Union

from .blocks import Block, Drawing
from .program import Task
from .propagate import prove_unique
from .semantic import (
    ARABIC_GLYPHS,
    GLYPHS,
    SemanticResult,
    SemanticTask,
    _internal_token,
    _private_rules,
    _spell_number,
)

__all__ = [
    "CUSTOM_SCHEMA",
    "CUSTOM_GLYPHS",
    "SUPPORTED_CHARS",
    "ANSWER_TYPES",
    "RELATIONS",
    "CustomSpecError",
    "CustomTask",
    "validate_custom_spec",
    "generate_custom_task",
    "generate_custom_tasks",
    "load_custom_task",
    "load_custom_tasks",
    "custom_leak_check",
    "normalize_answer",
    "unsupported_chars",
    "compose_custom_text",
]

ANSWER_TYPES = ("number", "word", "letter", "free_text")
RELATIONS = ("below", "above", "right", "left")

# Punctuation glyphs extending the semantic table (custom.py only;
# semantic.py is not edited).  5x7, '#' ink, pairwise distinct
# from every semantic glyph (asserted below).
_PUNCT = {
    ".": (".....", ".....", ".....", ".....", ".....", ".##..", ".##.."),
    ",": (".....", ".....", ".....", ".....", ".##..", ".##..", ".#..."),
    ":": (".....", ".##..", ".##..", ".....", ".##..", ".##..", "....."),
    ";": (".....", ".##..", ".##..", ".....", ".##..", ".##..", ".#..."),
    "?": (".###.", "#...#", "....#", "...#.", "..#..", ".....", "..#.."),
    "!": ("..#..", "..#..", "..#..", "..#..", "..#..", ".....", "..#.."),
    "'": ("..#..", "..#..", ".#...", ".....", ".....", ".....", "....."),
    '"': (".#.#.", ".#.#.", ".#.#.", ".....", ".....", ".....", "....."),
    "(": ("...#.", "..#..", ".#...", ".#...", ".#...", "..#..", "...#."),
    ")": (".#...", "..#..", "...#.", "...#.", "...#.", "..#..", ".#..."),
    "/": ("....#", "....#", "...#.", "..#..", ".#...", "#....", "#...."),
    "%": ("##..#", "##.#.", "....#", "...#.", "..#..", ".#...", "#..##"),
    "=": (".....", ".....", "#####", ".....", "#####", ".....", "....."),
    "<": ("...#.", "..#..", ".#...", "#....", ".#...", "..#..", "...#."),
    ">": (".#...", "..#..", "...#.", "....#", "...#.", "..#..", ".#..."),
}

CUSTOM_GLYPHS: Dict[str, Tuple[str, ...]] = {**GLYPHS, **_PUNCT}
SUPPORTED_CHARS = frozenset(CUSTOM_GLYPHS)


def _validate_custom_glyphs() -> None:
    seen: Dict[Tuple[str, ...], str] = {}
    for ch, rows in CUSTOM_GLYPHS.items():
        assert len({len(r) for r in rows}) == 1, ch
        assert all(set(r) <= set("#o.") for r in rows), ch
        assert rows not in seen, (ch, seen.get(rows))
        seen[rows] = ch


_validate_custom_glyphs()

_ARABIC_SET = frozenset(ARABIC_GLYPHS)
_CHAR_SPACING_PX = 1
_WORD_GAP_PX = 3
_LINE_GAP_PX = 2
_PART_GAP_PX = 2
_MAX_GRID_DIM = 1000
_MAX_GRID_CELLS = 1_000_000
_MAX_SCALE = 100
_MAX_AUTO_SCALE = 64
_MAX_QUESTION_CHARS = 10_000
_MAX_ANSWER_CHARS = 500
_MAX_CANDIDATES = 64
_MAX_PARTS = 16

CUSTOM_SCHEMA: Dict[str, object] = {
    "question": "string, required, non-empty",
    "answer": "string (or int for number); required unless parts given",
    "parts": ("list of {answer|text, answer_type?, relation?, role?}; "
              "alternative to answer, >= 2 parts"),
    "answer_type": "number|word|letter|free_text; required with answer, "
                   "default free_text for parts",
    "width": "int, optional grid width (auto if omitted)",
    "height": "int, optional grid height (auto if omitted)",
    "symbol": "single non-alphanumeric character, default '+'",
    "dot_symbol": "single character for Arabic dots, default '-'",
    "scale": "int >= 1, optional (auto from grid size, else 2)",
    "candidates": ("list of alternative answers (same shape as answer; "
                   "for parts, list of part lists) for classification"),
    "public_count": "bool, default true: state exact filled count",
    "allow_answer_in_question": "bool, default false",
    "connect": "bool, default false: draw connector between parts",
}

_TOP_KEYS = frozenset(CUSTOM_SCHEMA)
_PART_KEYS = frozenset({"answer", "text", "answer_type", "relation", "role"})


class CustomSpecError(ValueError):
    """Schema / leak / ambiguity rejection, with every error found."""

    def __init__(self, errors: Union[str, Sequence[str]]):
        self.errors: List[str] = ([errors] if isinstance(errors, str)
                                  else list(errors))
        super().__init__("; ".join(self.errors))


# ---------------------------------------------------------------------------
# Normalization
# ---------------------------------------------------------------------------

def unsupported_chars(text: str) -> List[str]:
    """Sorted distinct characters of ``text`` with no glyph."""
    return sorted({ch for ch in text if ch not in SUPPORTED_CHARS})


def _has_arabic(text: str) -> bool:
    return any(ch in _ARABIC_SET for ch in text)


def _check_mixed_tokens(text: str, errors: List[str], what: str) -> None:
    for token in re.split(r"\s+", text):
        if not token:
            continue
        arabic = any(ch in _ARABIC_SET for ch in token)
        latin_digit = any(ch.isascii() and ch.isalnum() for ch in token)
        if arabic and latin_digit:
            errors.append(
                f"{what} token {token!r} mixes Arabic with Latin/digits; "
                f"separate with spaces, a newline, or parts "
                f"(direction would be ambiguous)")


def _normalize_number(raw: object, errors: List[str], what: str) -> str:
    if isinstance(raw, bool):
        errors.append(f"{what} must be a number string or int, got bool")
        return ""
    if isinstance(raw, int):
        return str(raw)
    if not isinstance(raw, str):
        errors.append(f"{what} must be a string or int for answer_type "
                      f"number, got {type(raw).__name__}")
        return ""
    text = raw.strip()
    if not re.fullmatch(r"[+-]?\d+(\.\d+)?", text):
        errors.append(f"{what} {raw!r} is not a plain number "
                      f"(expected e.g. '105', '-3', '1.5')")
        return ""
    sign = ""
    if text[0] in "+-":
        sign, text = text[0], text[1:]
    if "." in text:
        whole, frac = text.split(".")
        frac = frac.rstrip("0")
    else:
        whole, frac = text, ""
    whole = whole.lstrip("0") or "0"
    out = whole + ("." + frac if frac else "")
    if out == "0":
        sign = ""
    return ("-" if sign == "-" else "") + out


def normalize_answer(raw: object, answer_type: str,
                     what: str = "answer") -> str:
    """Normalize one answer value; raises CustomSpecError."""
    errors: List[str] = []
    out = _normalize_answer(raw, answer_type, what, errors)
    if errors:
        raise CustomSpecError(errors)
    return out


def _normalize_answer(raw: object, answer_type: str, what: str,
                      errors: List[str]) -> str:
    if answer_type == "number":
        return _normalize_number(raw, errors, what)
    if not isinstance(raw, str):
        errors.append(f"{what} must be a string, got "
                      f"{type(raw).__name__}")
        return ""
    if len(raw) > _MAX_ANSWER_CHARS:
        errors.append(f"{what} exceeds {_MAX_ANSWER_CHARS} characters")
        return ""
    if answer_type == "letter":
        text = raw.strip().upper()
        if len(text) != 1:
            errors.append(f"{what} {raw!r} is not a single letter")
            return ""
        if not (text.isalpha()):
            errors.append(f"{what} {raw!r} is not a letter")
            return ""
    elif answer_type == "word":
        text = raw.strip().upper()
        if not text or any(ch.isspace() for ch in text):
            errors.append(f"{what} {raw!r} is not a single word "
                          f"(use free_text for spaces/newlines)")
            return ""
        if not any(ch.isalnum() or ch in _ARABIC_SET for ch in text):
            errors.append(f"{what} {raw!r} contains no letter or digit")
            return ""
    elif answer_type == "free_text":
        lines = []
        for line in raw.strip().split("\n"):
            collapsed = re.sub(r"[ \t]+", " ", line.strip()).upper()
            if not collapsed:
                errors.append(f"{what} contains an empty line")
                return ""
            lines.append(collapsed)
        text = "\n".join(lines)
        if not any(ch.isalnum() or ch in _ARABIC_SET for ch in text):
            errors.append(f"{what} {raw!r} contains no letter or digit")
            return ""
    else:
        errors.append(f"unknown answer_type {answer_type!r}")
        return ""
    bad = unsupported_chars(text.replace("\n", ""))
    if bad:
        errors.append(
            f"{what} {raw!r} has characters with no glyph: "
            + ", ".join(repr(c) for c in bad)
            + " (supported: digits, Latin A-Z, Arabic "
            + "".join(ARABIC_GLYPHS) + ", space, - + . , : ; ? ! ' \" "
            "( ) / % = < >)")
        return ""
    _check_mixed_tokens(text, errors, what)
    return text if not errors else ""


def _answer_leaks(answer: str, answer_type: str, question: str) -> bool:
    """Documented leak rule for one answer text in the question."""
    if answer_type in ("word", "free_text"):
        # Whole answer (each line of a multi-line answer) as a
        # case-insensitive substring.
        q = question.casefold()
        return any(line.casefold() in q
                   for line in answer.split("\n") if line)
    if answer_type == "number":
        return bool(re.search(rf"(?<!\d){re.escape(answer)}(?!\d)",
                              question))
    # letter: standalone token (quoted counts), not inside a word.
    return bool(re.search(
        rf"(?<![A-Za-z\u0600-\u06FF]){re.escape(answer)}"
        rf"(?![A-Za-z\u0600-\u06FF])", question, re.IGNORECASE))


# ---------------------------------------------------------------------------
# Composition (custom.py only; semantic.py untouched)
# ---------------------------------------------------------------------------

def _glyph_w(ch: str) -> int:
    return len(CUSTOM_GLYPHS[ch][0])


def _word_width_px(word: str) -> int:
    return (sum(_glyph_w(c) for c in word)
            + _CHAR_SPACING_PX * (len(word) - 1))


def _wrap_line(line: str, max_width_px: Optional[int]) -> List[str]:
    words = line.split(" ")
    if max_width_px is None:
        return [line]
    lines: List[str] = []
    current = ""
    for word in words:
        trial = word if not current else current + " " + word
        trial_w = (sum(_word_width_px(w) for w in trial.split(" "))
                   + _WORD_GAP_PX * (len(trial.split(" ")) - 1))
        if current and trial_w > max_width_px:
            lines.append(current)
            current = word
        else:
            current = trial
    if current:
        lines.append(current)
    return lines


def compose_custom_text(
        text: str, scale: int = 1,
        max_width_px: Optional[int] = None,
) -> Tuple[Dict[Tuple[int, int], str], int, int]:
    """Compose normalized text into ink cells.

    Returns ``(cells, width, height)`` in grid cells; cells map
    (x, y) to ink class ('#' body, 'o' Arabic dot).  Explicit
    newlines are lines; lines wrap at word boundaries when
    ``max_width_px`` (in glyph pixels, pre-scale) is given.
    Arabic tokens are internally right-to-left; tokens on a line
    run left-to-right in logical order; an Arabic-first line is
    right-aligned in the block, other lines left-aligned.
    Glyphs are bottom-aligned within their line.
    """
    if scale < 1:
        raise ValueError("scale >= 1 required")
    wrapped: List[str] = []
    for line in text.split("\n"):
        wrapped.extend(_wrap_line(line, max_width_px))
    line_words = [line.split(" ") for line in wrapped]
    line_widths = [
        sum(_word_width_px(w) for w in words)
        + _WORD_GAP_PX * (len(words) - 1) for words in line_words]
    line_heights = [
        max(len(CUSTOM_GLYPHS[c]) for w in words for c in w)
        for words in line_words]
    width_px = max(line_widths)
    height_px = sum(line_heights) + _LINE_GAP_PX * (len(wrapped) - 1)
    cells: Dict[Tuple[int, int], str] = {}
    y_px = 0
    for words, lw, lh in zip(line_words, line_widths, line_heights):
        first = words[0]
        arabic_first = _has_arabic(first)
        x_px = (width_px - lw) if arabic_first else 0
        for wi, word in enumerate(words):
            chars = list(word)
            if _has_arabic(word):
                chars.reverse()
            for ch in chars:
                rows = CUSTOM_GLYPHS[ch]
                y_off = y_px + (lh - len(rows))
                for gy, row in enumerate(rows):
                    for gx, ink in enumerate(row):
                        if ink == ".":
                            continue
                        for dy in range(scale):
                            for dx in range(scale):
                                cells[((x_px + gx) * scale + dx,
                                       (y_off + gy) * scale + dy)] = ink
                x_px += _glyph_w(ch) + _CHAR_SPACING_PX
            x_px -= _CHAR_SPACING_PX
            if wi < len(words) - 1:
                x_px += _WORD_GAP_PX
        y_px += lh + _LINE_GAP_PX
    return cells, width_px * scale, height_px * scale


def _compose_parts(
        parts: Sequence[Dict[str, str]], scale: int,
        max_width_px: Optional[int], connect: bool,
) -> Tuple[Dict[Tuple[int, int], str], int, int,
                   List[Tuple[int, int, int, int]]]:
    """Joint composition of multi-part answer.

    Each part is composed as a block; part i is placed relative
    to part i-1 by its relation (below/above: aligned to the
    previous part's left edge, or right edge when the part is
    Arabic-first; right/left: aligned to its top edge), with a
    fixed blank gap.  ``connect`` draws a straight connector
    segment through the gap between the two blocks.  Coordinates
    are normalized so the joint block starts at (0, 0).
    Returns cells, width, height, per-part bboxes (inclusive).
    """
    blocks = []
    for part in parts:
        cells, w, h = compose_custom_text(
            part["answer"], scale=scale, max_width_px=max_width_px)
        blocks.append((cells, w, h))
    gap = _PART_GAP_PX * scale
    origins: List[Tuple[int, int]] = [(0, 0)]
    for i in range(1, len(parts)):
        px, py = origins[-1]
        pw, ph = blocks[i - 1][1], blocks[i - 1][2]
        w, h = blocks[i][1], blocks[i][2]
        rel = parts[i].get("relation", "below")
        arabic = _has_arabic(parts[i]["answer"].split("\n")[0]
                             .split(" ")[0])
        if rel == "below":
            x = px + pw - w if arabic else px
            origins.append((x, py + ph + gap))
        elif rel == "above":
            x = px + pw - w if arabic else px
            origins.append((x, py - gap - h))
        elif rel == "right":
            origins.append((px + pw + gap, py))
        elif rel == "left":
            origins.append((px - gap - w, py))
        else:  # validated earlier
            raise ValueError(f"unknown relation {rel!r}")
    min_x = min(o[0] for o in origins)
    min_y = min(o[1] for o in origins)
    origins = [(x - min_x, y - min_y) for x, y in origins]
    width = max(o[0] + b[1] for o, b in zip(origins, blocks))
    height = max(o[1] + b[2] for o, b in zip(origins, blocks))
    cells: Dict[Tuple[int, int], str] = {}
    bboxes: List[Tuple[int, int, int, int]] = []
    for (ox, oy), (bcells, w, h) in zip(origins, blocks):
        for (x, y), ink in bcells.items():
            cells[(ox + x, oy + y)] = ink
        bboxes.append((ox, oy, ox + w - 1, oy + h - 1))
    if connect:
        for i in range(1, len(parts)):
            x0, y0, x1, y1 = bboxes[i - 1]
            a0, b0, a1, b1 = bboxes[i]
            rel = parts[i].get("relation", "below")
            if rel in ("below", "above"):
                cx = (max(x0, a0) + min(x1, a1)) // 2 \
                    if max(x0, a0) <= min(x1, a1) else (x0 + x1) // 2
                lo, hi = (y1 + 1, b0 - 1) if rel == "below" \
                    else (b1 + 1, y0 - 1)
                for y in range(lo, hi + 1):
                    cells.setdefault((cx, y), "#")
            else:
                cy = (max(y0, b0) + min(y1, b1)) // 2 \
                    if max(y0, b0) <= min(y1, b1) else (y0 + y1) // 2
                lo, hi = (x1 + 1, a0 - 1) if rel == "right" \
                    else (a1 + 1, x0 - 1)
                for x in range(lo, hi + 1):
                    cells.setdefault((x, cy), "#")
    return cells, width, height, bboxes


def _text_size_px(text: str,
                  max_width_px: Optional[int]) -> Tuple[int, int]:
    """Glyph-pixel size of compose_custom_text, without cells.
    Used by auto-scale search (composing at every candidate
    scale would build huge cell dicts)."""
    wrapped: List[str] = []
    for line in text.split("\n"):
        wrapped.extend(_wrap_line(line, max_width_px))
    widths, heights = [], []
    for line in wrapped:
        words = line.split(" ")
        widths.append(sum(_word_width_px(w) for w in words)
                      + _WORD_GAP_PX * (len(words) - 1))
        heights.append(max(len(CUSTOM_GLYPHS[c])
                           for w in words for c in w))
    return max(widths), sum(heights) + _LINE_GAP_PX * (len(wrapped) - 1)


def _answer_size_px(answer_repr: str,
                    parts: Optional[Sequence[Dict[str, str]]],
                    max_width_px: Optional[int]) -> Tuple[int, int]:
    if parts is None:
        return _text_size_px(answer_repr, max_width_px)
    sizes = [_text_size_px(p["answer"], max_width_px) for p in parts]
    origins: List[Tuple[int, int]] = [(0, 0)]
    for i in range(1, len(parts)):
        px, py = origins[-1]
        pw, ph = sizes[i - 1]
        w, h = sizes[i]
        rel = parts[i].get("relation", "below")
        arabic = _has_arabic(parts[i]["answer"].split("\n")[0]
                             .split(" ")[0])
        if rel == "below":
            origins.append((px + pw - w if arabic else px,
                            py + ph + _PART_GAP_PX))
        elif rel == "above":
            origins.append((px + pw - w if arabic else px,
                            py - _PART_GAP_PX - h))
        elif rel == "right":
            origins.append((px + pw + _PART_GAP_PX, py))
        else:  # left
            origins.append((px - _PART_GAP_PX - w, py))
    min_x = min(o[0] for o in origins)
    min_y = min(o[1] for o in origins)
    return (max(o[0] - min_x + sz[0] for o, sz in zip(origins, sizes)),
            max(o[1] - min_y + sz[1] for o, sz in zip(origins, sizes)))


def _compose_answer(
        answer_repr: str,
        parts: Optional[Sequence[Dict[str, str]]],
        scale: int, max_width_px: Optional[int], connect: bool,
) -> Tuple[Dict[Tuple[int, int], str], int, int,
           List[Tuple[int, int, int, int]]]:
    if parts is not None:
        return _compose_parts(parts, scale, max_width_px, connect)
    cells, w, h = compose_custom_text(answer_repr, scale=scale,
                                      max_width_px=max_width_px)
    return cells, w, h, [(0, 0, w - 1, h - 1)]


def _render(
        answer_repr: str,
        parts: Optional[Sequence[Dict[str, str]]],
        width: int, height: int, scale: int,
        internal_symbol: str, internal_dot: Optional[str],
        color: str, connect: bool,
        max_width_px: Optional[int],
        offset: Optional[Tuple[int, int]] = None,
) -> Tuple[Drawing, Tuple[int, int, int, int],
           List[Tuple[int, int, int, int]]]:
    cells, cw, ch, part_boxes = _compose_answer(
        answer_repr, parts, scale, max_width_px, connect)
    if cw > width or ch > height:
        raise ValueError(
            f"answer {answer_repr!r} at scale {scale} needs "
            f"{cw}x{ch}, grid is {width}x{height}")
    ox, oy = offset if offset is not None else \
        ((width - cw) // 2, (height - ch) // 2)
    if ox < 0 or oy < 0 or ox + cw > width or oy + ch > height:
        raise ValueError("composition offset outside grid")
    blocks = []
    for (x, y), ink in cells.items():
        sym = internal_symbol if ink == "#" else \
            (internal_dot or internal_symbol)
        blocks.append(Block(x=ox + x, y=oy + y, color=color, symbol=sym))
    drawing = Drawing.from_cells(width, height, blocks)
    bbox = (ox, oy, ox + cw - 1, oy + ch - 1)
    abs_boxes = [(ox + a, oy + b, ox + c, oy + d)
                 for a, b, c, d in part_boxes]
    return drawing, bbox, abs_boxes


def _has_dot_ink(text: str) -> bool:
    return any("o" in row for ch in text if ch in CUSTOM_GLYPHS
               for row in CUSTOM_GLYPHS[ch])


# ---------------------------------------------------------------------------
# Schema validation
# ---------------------------------------------------------------------------

def _is_int(v: object) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


def _validate_parts(raw_parts: object, default_type: str,
                    errors: List[str], what: str,
                    template: Optional[List[Dict[str, str]]] = None,
) -> Optional[List[Dict[str, str]]]:
    """Validate a parts list.  ``template`` (the answer's parts)
    pins candidate structure: same count, same relations."""
    if not isinstance(raw_parts, list):
        errors.append(f"{what} must be a list of part objects")
        return None
    if template is None and len(raw_parts) < 2:
        errors.append(f"{what} needs at least 2 parts "
                      f"(use answer for a single-part answer)")
        return None
    if len(raw_parts) > _MAX_PARTS:
        errors.append(f"{what} has more than {_MAX_PARTS} parts")
        return None
    if template is not None and len(raw_parts) != len(template):
        errors.append(f"{what} has {len(raw_parts)} parts, answer has "
                      f"{len(template)}; candidates must match the "
                      f"answer's part structure")
        return None
    parts: List[Dict[str, str]] = []
    for i, raw in enumerate(raw_parts):
        pwhat = f"{what}[{i}]"
        # Candidate parts may be bare strings (structure inherited).
        if isinstance(raw, str) or _is_int(raw):
            raw = {"answer": raw}
        if not isinstance(raw, dict):
            errors.append(f"{pwhat} must be an object")
            continue
        unknown = sorted(set(raw) - _PART_KEYS)
        if unknown:
            errors.append(f"{pwhat} has unknown keys: {unknown}")
        if "answer" in raw and "text" in raw:
            errors.append(f"{pwhat} gives both answer and text; "
                          f"give exactly one")
            continue
        if "answer" not in raw and "text" not in raw:
            errors.append(f"{pwhat} is missing answer/text")
            continue
        ptype = raw.get("answer_type", default_type)
        if ptype not in ANSWER_TYPES:
            errors.append(f"{pwhat}.answer_type {ptype!r} not in "
                          f"{ANSWER_TYPES}")
            continue
        relation = raw.get("relation")
        if i == 0:
            if relation not in (None, "start"):
                errors.append(f"{pwhat}.relation must be omitted for "
                              f"the first part")
            relation = "start"
        else:
            if relation is None:
                relation = template[i]["relation"] if template \
                    else "below"
            if relation not in RELATIONS:
                errors.append(
                    f"{pwhat}.relation {relation!r} not in {RELATIONS} "
                    f"(spatial relation to previous part; use role "
                    f"for a semantic relation label)")
                continue
            if template is not None and \
                    relation != template[i]["relation"]:
                errors.append(f"{pwhat}.relation {relation!r} differs "
                              f"from answer part relation "
                              f"{template[i]['relation']!r}")
                continue
        role = raw.get("role", "")
        if not isinstance(role, str):
            errors.append(f"{pwhat}.role must be a string")
            continue
        value = raw["answer"] if "answer" in raw else raw["text"]
        text = _normalize_answer(value, ptype, pwhat, errors)
        if not text:
            continue
        parts.append({"answer": text, "answer_type": ptype,
                      "relation": relation, "role": role})
    if errors or len(parts) != len(raw_parts):
        return None
    return parts


def _parts_repr(parts: Sequence[Dict[str, str]]) -> str:
    # '|' has no glyph and is rejected in answers, so the join is
    # unambiguous.
    return " | ".join(p["answer"] for p in parts)


def validate_custom_spec(spec: object) -> Dict[str, object]:
    """Validate + normalize a custom spec dict.

    Returns the normalized spec (defaults explicit, answer and
    candidates normalized).  Raises CustomSpecError listing every
    problem found: missing/empty fields, unknown keys, bad types,
    unsupported characters (listed), duplicate candidates, and
    answer-in-question leaks (unless explicitly allowed).
    Grid-fit and rendered-ambiguity checks happen in
    ``generate_custom_task`` (they need the grid).
    """
    errors: List[str] = []
    if not isinstance(spec, dict):
        raise CustomSpecError(
            f"spec must be a JSON object, got {type(spec).__name__}")
    unknown = sorted(set(spec) - _TOP_KEYS)
    if unknown:
        errors.append(f"unknown keys: {unknown} "
                      f"(allowed: {sorted(_TOP_KEYS)})")

    question = spec.get("question")
    if not isinstance(question, str) or not question.strip():
        errors.append("question is required and must be a non-empty "
                      "string")
        question = ""
    elif len(question) > _MAX_QUESTION_CHARS:
        errors.append(f"question exceeds {_MAX_QUESTION_CHARS} "
                      f"characters")

    has_answer = "answer" in spec
    has_parts = "parts" in spec
    if has_answer and has_parts:
        errors.append("give exactly one of answer / parts, not both")
    if not has_answer and not has_parts:
        errors.append("missing answer (or parts for multi-part)")

    answer_type = spec.get("answer_type")
    if has_answer and not has_parts and answer_type is None:
        errors.append("answer_type is required with answer "
                      f"(one of {ANSWER_TYPES})")
    if answer_type is None:
        answer_type = "free_text"
    if answer_type not in ANSWER_TYPES:
        errors.append(f"answer_type {answer_type!r} not in "
                      f"{ANSWER_TYPES}")
        answer_type = "free_text"

    answer = ""
    parts: Optional[List[Dict[str, str]]] = None
    if has_parts and not has_answer:
        parts = _validate_parts(spec.get("parts"), answer_type,
                                errors, "parts")
        if parts is not None:
            answer = _parts_repr(parts)
    elif has_answer and not has_parts:
        answer = _normalize_answer(spec.get("answer"), answer_type,
                                   "answer", errors)

    width, height, scale = spec.get("width"), spec.get("height"), \
        spec.get("scale")
    for name, value in (("width", width), ("height", height),
                        ("scale", scale)):
        if value is not None and not _is_int(value):
            errors.append(f"{name} must be an integer, got {value!r}")
    if _is_int(width) and not (1 <= width <= _MAX_GRID_DIM):
        errors.append(f"width must be 1..{_MAX_GRID_DIM}")
    if _is_int(height) and not (1 <= height <= _MAX_GRID_DIM):
        errors.append(f"height must be 1..{_MAX_GRID_DIM}")
    if _is_int(width) and _is_int(height) and \
            width * height > _MAX_GRID_CELLS:
        errors.append(f"grid {width}x{height} exceeds "
                      f"{_MAX_GRID_CELLS} cells")
    if _is_int(scale) and not (1 <= scale <= _MAX_SCALE):
        errors.append(f"scale must be 1..{_MAX_SCALE}")

    symbol = spec.get("symbol", "+")
    dot_symbol = spec.get("dot_symbol", "-")
    for name, value in (("symbol", symbol), ("dot_symbol", dot_symbol)):
        if value is None and name == "dot_symbol":
            continue
        if not isinstance(value, str) or len(value) != 1 \
                or value == "." or value.isspace() or value.isalnum():
            errors.append(f"{name} must be a single non-alphanumeric "
                          f"character other than '.', got {value!r}")
        else:
            try:
                _internal_token(value)
            except ValueError:
                errors.append(f"{name} {value!r} cannot be an engine "
                              f"symbol token")
    if isinstance(symbol, str) and symbol == dot_symbol:
        errors.append("symbol and dot_symbol must differ")

    for name in ("public_count", "allow_answer_in_question", "connect"):
        if name in spec and not isinstance(spec[name], bool):
            errors.append(f"{name} must be a boolean")
    public_count = spec.get("public_count", True)
    allow_leak = spec.get("allow_answer_in_question", False)
    connect = spec.get("connect", False)
    if connect and not has_parts:
        errors.append("connect only applies to multi-part answers")

    # Dot ink needs a distinct dot symbol, else dotted/undotted
    # letters (e.g. ث vs س) encode identically.
    answer_texts = [p["answer"] for p in parts] if parts else [answer]
    if answer and any(_has_dot_ink(t) for t in answer_texts) \
            and dot_symbol is None:
        errors.append("answer contains Arabic dotted letters; "
                      "dot_symbol must be set (distinct from symbol) "
                      "or dotted/undotted letters encode identically")

    # Candidates.
    candidates: Optional[List[object]] = None
    candidate_parts: List[Optional[List[Dict[str, str]]]] = []
    raw_candidates = spec.get("candidates")
    if raw_candidates is not None:
        if not isinstance(raw_candidates, list) or not raw_candidates:
            errors.append("candidates must be a non-empty list")
        elif len(raw_candidates) > _MAX_CANDIDATES:
            errors.append(f"candidates exceeds {_MAX_CANDIDATES}")
        else:
            candidates = []
            for i, raw in enumerate(raw_candidates):
                if parts is not None:
                    cparts = _validate_parts(
                        raw, answer_type, errors, f"candidates[{i}]",
                        template=parts)
                    if cparts is None:
                        continue
                    candidate_parts.append(cparts)
                    candidates.append(_parts_repr(cparts))
                else:
                    text = _normalize_answer(
                        raw, answer_type, f"candidates[{i}]", errors)
                    if text:
                        candidate_parts.append(None)
                        candidates.append(text)
            if candidates is not None and answer:
                seen = set()
                for cand in candidates:
                    if cand == answer:
                        errors.append(
                            f"candidate {cand!r} duplicates the answer "
                            f"after normalization (ambiguous)")
                    elif cand in seen:
                        errors.append(
                            f"duplicate candidate {cand!r} after "
                            f"normalization (ambiguous encoding)")
                    seen.add(cand)  # type: ignore[arg-type]

    # Leak rule.
    if question and answer and not allow_leak:
        if parts is not None:
            for i, part in enumerate(parts):
                if _answer_leaks(part["answer"], part["answer_type"],
                                 question):
                    errors.append(
                        f"parts[{i}] answer {part['answer']!r} leaks "
                        f"into the question text; rephrase the "
                        f"question or set "
                        f"allow_answer_in_question=true")
        elif _answer_leaks(answer, answer_type, question):
            errors.append(
                f"answer {answer!r} leaks into the question text "
                f"({'substring' if answer_type in ('word', 'free_text') else 'standalone token'} "
                f"rule for {answer_type}); rephrase the question or "
                f"set allow_answer_in_question=true")

    if errors:
        raise CustomSpecError(errors)
    return {
        "question": question,
        "answer": answer,
        "parts": parts,
        "answer_type": answer_type,
        "width": width,
        "height": height,
        "symbol": symbol,
        "dot_symbol": dot_symbol,
        "scale": scale,
        "candidates": candidates,
        "candidate_parts": candidate_parts if candidates else None,
        "public_count": public_count,
        "allow_answer_in_question": allow_leak,
        "connect": connect,
    }


def _auto_candidates(answer: str, answer_type: str,
                     parts: Optional[List[Dict[str, str]]]) -> List[str]:
    """Default decode candidates when the caller supplies none.
    Number: nearby values.  Letter: same-script letters.
    Word / free_text / multi-part: only the answer (wrong-perfect
    then cannot be distinguished; supply candidates to enable it).
    """
    if parts is not None:
        return [answer]
    if answer_type == "number" and re.fullmatch(r"-?\d+", answer):
        value = int(answer)
        values = {value + d for d in range(-12, 13)}
        return sorted({str(v) for v in values} | {answer},
                      key=lambda s: (len(s.lstrip("-")), s))
    if answer_type == "letter":
        if answer in _ARABIC_SET:
            return list(ARABIC_GLYPHS)
        return [chr(c) for c in range(ord("A"), ord("Z") + 1)]
    return [answer]


# ---------------------------------------------------------------------------
# Custom task
# ---------------------------------------------------------------------------

@dataclass
class CustomTask(SemanticTask):
    """SemanticTask with kind='custom' plus the normalized spec.

    ``answer_text`` is the normalized answer (parts joined by
    ' | '); ``candidates`` includes the answer and alternatives.
    Scoring is inherited: ``verify_semantic_answer`` gives the
    binary verdict + content/form scores + classification
    (correct-perfect / correct-imperfect / wrong-perfect /
    wrong-imperfect / undecodable).  ``verify_custom_answer``
    adds per-part diagnostics for multi-part answers.
    """
    spec: Dict[str, object] = field(default_factory=dict)
    answer_type: str = "free_text"
    parts: Optional[Tuple[Dict[str, str], ...]] = None
    connect: bool = False
    leak_allowed: bool = False
    prompt_style: str = "clear"
    part_bboxes: Tuple[Tuple[int, int, int, int], ...] = ()
    _candidate_parts: Dict[str, Optional[List[Dict[str, str]]]] = \
        field(default_factory=dict, repr=False)
    _max_width_px: Optional[int] = field(default=None, repr=False)

    def candidate_ideal(self, text: str) -> Drawing:
        if text not in self._candidate_parts and text != self.answer_text:
            if self.parts is not None:
                raise ValueError(
                    f"{text!r} is not a known candidate of this "
                    f"multi-part task")
            cparts = None
        else:
            cparts = self._candidate_parts.get(text)
            if text == self.answer_text and self.parts is not None:
                cparts = [dict(p) for p in self.parts]
        # Render at the answer composition's origin: the prompt
        # states that bounding box, so a wrong answer drawn
        # perfectly sits there, not re-centred.  Fall back to
        # centred only if the candidate overflows at that origin.
        try:
            drawing, _, _ = _render(
                text, cparts, self.task.width, self.task.height,
                self.scale, self.internal_symbol, self.internal_dot,
                self.color, self.connect, self._max_width_px,
                offset=(self.bbox[0], self.bbox[1]))
        except ValueError:
            drawing, _, _ = _render(
                text, cparts, self.task.width, self.task.height,
                self.scale, self.internal_symbol, self.internal_dot,
                self.color, self.connect, self._max_width_px)
        return drawing

    def ideal_plain_rows(self) -> Tuple[str, ...]:
        """Ideal as plain-grid lines (the model's answer format)."""
        reverse = {self.internal_symbol: self.symbol}
        if self.internal_dot and self.dot_symbol:
            reverse[self.internal_dot] = self.dot_symbol
        return tuple(
            "".join(reverse.get(b.symbol, b.symbol) if b else "."
                    for b in row)
            for row in self.ideal.cells)

    def verify_custom_answer(self, answer: str) -> Dict[str, object]:
        """Joint verdict/classification + per-part diagnostics.

        Per-part: cells inside the part's bounding box matching
        the ideal region exactly (content match), so a multi-part
        answer with one wrong part is located, while the joint
        binary verdict remains the headline.
        """
        result = self.verify_semantic_answer(answer)
        lines = [ln.rstrip("\n")
                 for ln in answer.strip("\n").split("\n")]
        part_diag = []
        for i, (x0, y0, x1, y1) in enumerate(self.part_bboxes):
            ideal_rows = self.ideal_plain_rows()
            total = (x1 - x0 + 1) * (y1 - y0 + 1)
            matching = 0
            for y in range(y0, y1 + 1):
                line = lines[y] if y < len(lines) else ""
                for x in range(x0, x1 + 1):
                    got = line[x] if x < len(line) else None
                    if got == ideal_rows[y][x]:
                        matching += 1
            part_diag.append({
                "part": i,
                "bbox": (x0, y0, x1, y1),
                "exact": matching == total,
                "cells_matching": matching,
                "cells_total": total,
            })
        return {
            "classification": result.classification,
            "verdict": result.write.verdict,
            "semantic_correct": result.semantic_correct,
            "decoded_text": result.decoded_text,
            "decode_distance": result.decode_distance,
            "parts": part_diag,
            "write": result.write.to_dict(),
        }


def custom_leak_check(task: CustomTask) -> List[str]:
    """Audit the generated prompt: answer leak (per documented
    rule, applied to the whole prompt) + ideal-row leak.
    Returns [] when clean.  A task built with
    allow_answer_in_question may legitimately report the
    question leak; ``task.leak_allowed`` records that choice.
    """
    leaks: List[str] = []
    if task.parts is not None:
        for i, part in enumerate(task.parts):
            if _answer_leaks(part["answer"], part["answer_type"],
                             task.prompt):
                leaks.append(f"parts[{i}] answer {part['answer']!r} "
                             f"appears in prompt")
    elif _answer_leaks(task.answer_text, task.answer_type, task.prompt):
        leaks.append(f"answer {task.answer_text!r} appears in prompt")
    for row in task.ideal_plain_rows():
        if row.strip(".") and row in task.prompt:
            leaks.append("ideal row appears in prompt")
            break
    return leaks


# ---------------------------------------------------------------------------
# Generation
# ---------------------------------------------------------------------------

def _boilerplate_leaks(answer: str, answer_type: str,
                       parts: Optional[List[Dict[str, str]]],
                       boilerplate: str) -> bool:
    if parts is not None:
        return any(_answer_leaks(p["answer"], p["answer_type"],
                                 boilerplate) for p in parts)
    return _answer_leaks(answer, answer_type, boilerplate)


def _connector_cells(parts, part_boxes):
    """Connector cells exactly as rendered (mirror of Rust)."""
    out = []
    for i in range(1, len(parts)):
        x0, y0, x1, y1 = part_boxes[i - 1]
        a0, b0, a1, b1 = part_boxes[i]
        rel = parts[i]["relation"]
        if rel in ("below", "above"):
            cx = (max(x0, a0) + min(x1, a1)) // 2 \
                if max(x0, a0) <= min(x1, a1) else (x0 + x1) // 2
            lo, hi = (y1 + 1, b0 - 1) if rel == "below" else (b1 + 1, y0 - 1)
            out.extend((cx, y) for y in range(lo, hi + 1))
        else:
            cy = (max(y0, b0) + min(y1, b1)) // 2 \
                if max(y0, b0) <= min(y1, b1) else (y0 + y1) // 2
            lo, hi = (x1 + 1, a0 - 1) if rel == "right" else (a1 + 1, x0 - 1)
            out.extend((x, cy) for x in range(lo, hi + 1))
    return out


def _prompt_texts(question: str, width: int, height: int,
                  symbol: str, dot_symbol: Optional[str],
                  bbox: Tuple[int, int, int, int], n_filled: int,
                  public_count: bool,
                  parts: Optional[List[Dict[str, str]]],
                  connector=(), scale: int = 1,
                  has_arabic_answer: bool = False,
                  has_non_arabic_answer: bool = True,
                  wraps: bool = False,
                  ) -> List[Tuple[str, str, str]]:
    """(style, full prompt, boilerplate) attempts, clearest first.

    Variants exist so a leak-free form exists even when the
    answer collides with one form's wording/numbers: numbered
    vs lettered part names, digit vs spelled part count, and a
    form with no "from 0" coordinate range (small numeric
    answers).  The first boilerplate with no answer leak wins.
    """
    x0, y0, x1, y1 = bbox
    spelled = ["zero", "one", "two", "three", "four", "five", "six",
               "seven", "eight", "nine", "ten", "eleven", "twelve",
               "thirteen", "fourteen", "fifteen", "sixteen"]
    layout = layout_alt = layout_code = layout_code_alt = ""
    if parts is not None:
        rels = ", ".join(
            f"part {i + 1} {parts[i]['relation']} part {i}"
            for i in range(1, len(parts)))
        layout = (f" The answer has {len(parts)} parts composed "
                  f"jointly in one grid: {rels}, in that order.")
        rels_alt = ", ".join(
            f"part {chr(65 + i)} {parts[i]['relation']} "
            f"part {chr(64 + i)}"
            for i in range(1, len(parts)))
        layout_alt = (f" The answer has {spelled[len(parts)]} parts "
                      f"composed jointly in one grid: {rels_alt}, "
                      f"in that order.")
        codes = {"below": "B", "above": "A", "right": "R", "left": "L"}
        layout_code = " LAYOUT=" + ",".join(
            f"{i + 1}:{codes[parts[i]['relation']]}"
            for i in range(1, len(parts)))
        layout_code_alt = " LAYOUT=" + ",".join(
            f"{chr(65 + i)}:{codes[parts[i]['relation']]}"
            for i in range(1, len(parts)))
    dot_text = f" for the body and {dot_symbol!r} for dots" \
        if dot_symbol else ""
    count_text = f" Exactly {n_filled} cells are filled." \
        if public_count else ""
    connector_text = (
        " A one-cell-wide connector in the body symbol joins "
        "consecutive parts through exactly these cells: "
        + ", ".join(f"({x},{y})" for x, y in connector) + "."
        if connector else "")
    connector_code = (
        " CONNECT=" + ";".join(f"({x},{y})" for x, y in connector)
        if connector else "")
    output_text = (
        f"{symbol!r} where a body cell is filled, "
        f"{dot_symbol!r} where a dot cell is filled, "
        "'.' where empty" if dot_symbol else
        "the filled symbol where filled, '.' where empty")
    # Prompt-only fairness fix mirrored from Rust (2026-12-20):
    # composition block (not ink bounding box), literal dot
    # statement, and glyph/layout conventions.  Stored task
    # fields and ideals are unchanged.
    dot_sentence = ("" if dot_symbol else
                    " There are no dot cells in this drawing.")
    if has_arabic_answer and has_non_arabic_answer:
        cell_sizes = ("Arabic glyph cells are seven base pixels "
                      "wide by nine tall and other glyph cells are "
                      "five base pixels wide by seven tall")
    elif has_arabic_answer:
        cell_sizes = "each glyph cell is seven base pixels wide by nine tall"
    else:
        cell_sizes = "each glyph cell is five base pixels wide by seven tall"
    if has_arabic_answer:
        direction = ("Arabic letters are drawn in their isolated "
                     "forms, a word containing Arabic letters is "
                     "laid out right to left (its first character "
                     "is rightmost) with glyphs not mirrored, and "
                     "words and other characters run left to "
                     "right in their written order")
    else:
        direction = ("characters and words are laid out left to "
                     "right in their written order (the first "
                     "character is leftmost)")
    block_name = "its part block" if parts is not None else "the composition block"
    wrap_text = (
        "explicit line breaks are kept, and a line wider in base "
        "pixels than the grid width divided by the scale factor "
        "(rounded down) wraps at word boundaries" if wraps else
        "explicit line breaks are kept and lines are not wrapped")
    scale_word = _spell_number(max(scale, 0))
    conventions = (
        " Glyph conventions: each character is drawn in the "
        "conventional block-letter form of a fixed pixel font; "
        f"{cell_sizes}; the scale factor is {scale_word}, so each "
        f"base pixel becomes a {scale_word} by {scale_word} block "
        "of cells; adjacent characters within a word are "
        "separated by exactly one blank base-pixel column "
        "(scaled with the glyphs), words in a line by exactly "
        "three blank base-pixel columns, and lines by exactly "
        "two blank base-pixel rows; glyph cells are "
        f"bottom-aligned within their line; {direction}; a line "
        "whose first word contains Arabic letters is "
        f"right-aligned within {block_name} and every other line "
        f"is left-aligned; {wrap_text}.")
    parts_conventions = (
        " Consecutive part blocks are separated by exactly two "
        "blank base-pixel rows or columns (scaled with the "
        "glyphs) in the stated direction; a part below or above "
        "the previous part shares its left edge, unless the "
        "part's first word contains Arabic letters, in which "
        "case it shares the previous part's right edge; a part "
        "to the right or left shares the previous part's top "
        "edge." if parts is not None else "")
    block_sentence = (
        "The composition block (the rectangle spanning the glyph "
        "cells and any spacing or part gaps between them, "
        "including any empty rows or columns at the edges of "
        f"glyph cells) is exactly x {x0} to {x1}, y {y0} to "
        f"{y1}; ink need not touch all four sides of this block, "
        "and every cell outside it is empty.")
    clear = (
        f"Draw the answer as glyphs on the specified grid. "
        f"Grid width {width}, height {height}, x from 0 to "
        f"{width - 1} left to right, y from 0 to {height - 1} "
        f"top to bottom. Use only the symbol {symbol!r}{dot_text}. "
        f"{block_sentence}{dot_sentence}{count_text}{layout}"
        f"{parts_conventions}{connector_text}{conventions} Output "
        f"exactly {height} lines of exactly {width} characters "
        f"each: {output_text}. No other text.")
    clear_alt = (
        f"Draw the answer as glyphs on the specified grid. "
        f"Grid width {width}, height {height}. "
        f"Use only the symbol {symbol!r}{dot_text}. "
        f"{block_sentence}{dot_sentence}{count_text}{layout_alt}"
        f"{parts_conventions}{connector_text}{conventions} Output "
        f"exactly {height} lines of exactly {width} characters "
        f"each: {output_text}. No other text.")
    compact_conventions = (
        f" CBLOCK SC={scale_word} SP=one WG=three LG=two "
        "BOT-ALIGN DIR="
        + ("arabic-word-rtl" if has_arabic_answer else "ltr")
        + ("" if dot_symbol else " NODOT"))
    def compact(layout_part: str) -> str:
        return (
            f"[GRID {width}x{height} SYM={symbol!r}"
            + (f" DOT={dot_symbol!r}" if dot_symbol else "")
            + f" BBOX={x0},{y0},{x1},{y1}{compact_conventions}"
            + (f" N={n_filled}" if public_count else "")
            + layout_part + connector_code
            + f" OUT={height} lines x {width} chars, '.'=empty]")
    def coded(layout_part: str) -> str:
        return (
            f"[{width}x{height} {symbol!r}"
            + (f"/{dot_symbol!r}" if dot_symbol else "")
            + f" ({x0},{y0})-({x1},{y1}){compact_conventions}"
            + (f" #{n_filled}" if public_count else "")
            + layout_part + connector_code
            + f" {height}x{width} '.']")
    attempts = [("clear", clear), ("clear", clear_alt),
                ("compact", compact(layout_code)),
                ("compact", compact(layout_code_alt)),
                ("coded", coded(layout_code)),
                ("coded", coded(layout_code_alt))]
    return [(style, f"{question}\n{boiler}", boiler)
            for style, boiler in attempts]


def generate_custom_task(
        spec: Union[Dict[str, object], str],
        *, certify: bool = True, padding: int = 2) -> CustomTask:
    """Build one custom task from a spec dict or JSON string.

    Raises CustomSpecError on any schema, leak, ambiguity, or
    grid-fit problem.  ``certify=False`` skips prove_unique
    (task then issued unique=False, never claimed certified).
    """
    if isinstance(spec, str):
        try:
            spec = json.loads(spec)
        except json.JSONDecodeError as exc:
            raise CustomSpecError(f"invalid JSON: {exc}") from exc
    norm = validate_custom_spec(spec)
    question = str(norm["question"])
    answer = str(norm["answer"])
    answer_type = str(norm["answer_type"])
    parts = norm["parts"]  # type: ignore[assignment]
    symbol = str(norm["symbol"])
    dot_symbol = norm["dot_symbol"]  # type: ignore[assignment]
    public_count = bool(norm["public_count"])
    allow_leak = bool(norm["allow_answer_in_question"])
    connect = bool(norm["connect"])
    color = "red"
    internal_symbol = _internal_token(symbol)
    internal_dot = _internal_token(dot_symbol) if dot_symbol else None

    # Candidates: caller-supplied alternatives + the answer, or
    # documented defaults.  Candidate parts map for rendering.
    candidate_parts_map: Dict[str, Optional[List[Dict[str, str]]]] = {}
    if norm["candidates"] is not None:
        cand_texts = [answer] + list(norm["candidates"])  # type: ignore[arg-type]
        supplied = norm["candidate_parts"] or []
        candidate_parts_map[answer] = parts
        for text, cparts in zip(norm["candidates"], supplied):  # type: ignore[arg-type]
            candidate_parts_map[str(text)] = cparts
    else:
        cand_texts = _auto_candidates(answer, answer_type, parts)
        for text in cand_texts:
            candidate_parts_map[text] = parts if text == answer else None
    # Dot ink in any candidate also needs the dot symbol distinct.
    if dot_symbol is None and any(_has_dot_ink(t) for t in cand_texts):
        raise CustomSpecError(
            "a candidate contains Arabic dotted letters; dot_symbol "
            "must be set (distinct from symbol)")

    width_in, height_in, scale_in = norm["width"], norm["height"], \
        norm["scale"]

    def composed(scale: int, wrap: bool):
        """(sizes per candidate, max_width_px) at this scale."""
        max_w_px = None
        if wrap and width_in is not None:
            max_w_px = int(width_in) // scale  # type: ignore[arg-type]
        sizes = []
        for text in cand_texts:
            w_px, h_px = _answer_size_px(
                text, candidate_parts_map[text], max_w_px)
            sizes.append((w_px * scale, h_px * scale))
        return sizes, max_w_px

    def fits(scale: int, wrap: bool) -> bool:
        sizes, _ = composed(scale, wrap)
        return all((width_in is None or w <= int(width_in)) and  # type: ignore[arg-type]
                   (height_in is None or h <= int(height_in))  # type: ignore[arg-type]
                   for w, h in sizes)

    # Scale selection (documented in the format doc).
    if scale_in is not None:
        scale = int(scale_in)  # type: ignore[arg-type]
        wrap = width_in is not None
        sizes, max_width_px = composed(scale, wrap)
        for text, (w, h) in zip(cand_texts, sizes):
            if width_in is not None and w > int(width_in):  # type: ignore[arg-type]
                raise CustomSpecError(
                    f"grid too small: {'answer' if text == answer else 'candidate ' + repr(text)} "
                    f"needs width {w} at scale {scale}, grid width "
                    f"is {width_in}")
            if height_in is not None and h > int(height_in):  # type: ignore[arg-type]
                raise CustomSpecError(
                    f"grid too small: {'answer' if text == answer else 'candidate ' + repr(text)} "
                    f"needs height {h} at scale {scale}, grid height "
                    f"is {height_in}")
    elif width_in is None and height_in is None:
        scale, wrap = 2, False
        sizes, max_width_px = composed(scale, wrap)
    elif width_in is not None and height_in is not None:
        scale = next((s for s in range(_MAX_AUTO_SCALE, 0, -1)
                      if fits(s, wrap=True)), None)
        if scale is None:
            sizes1, _ = composed(1, wrap=True)
            raise CustomSpecError(
                f"grid too small: answer/candidates need "
                f"{max(w for w, _ in sizes1)}x"
                f"{max(h for _, h in sizes1)} even at scale 1, grid "
                f"is {width_in}x{height_in}")
        wrap = True
        sizes, max_width_px = composed(scale, wrap)
    else:
        # One dimension given: largest scale whose unwrapped
        # composition fits that dimension.
        scale = next((s for s in range(_MAX_AUTO_SCALE, 0, -1)
                      if fits(s, wrap=False)), None)
        if scale is None:
            raise CustomSpecError(
                "grid too small: answer/candidates do not fit the "
                "given dimension even at scale 1")
        wrap = False
        sizes, max_width_px = composed(scale, wrap)

    answer_size = sizes[cand_texts.index(answer)]
    max_w = max(w for w, _ in sizes)
    max_h = max(h for _, h in sizes)

    # Grid size + offset attempts: auto dimensions get padding;
    # attempts vary padding/offset so metadata numbers (size,
    # bbox) do not coincide with a numeric answer.
    pad_options = [padding, padding + 1, padding + 2, padding + 3,
                   padding + 4] if (width_in is None
                                    or height_in is None) else [padding]
    last_error: Optional[str] = None
    for pad in pad_options:
        width = int(width_in) if width_in is not None else max_w + 2 * pad  # type: ignore[arg-type]
        height = int(height_in) if height_in is not None else max_h + 2 * pad  # type: ignore[arg-type]
        if width * height > _MAX_GRID_CELLS:
            raise CustomSpecError(
                f"grid {width}x{height} exceeds {_MAX_GRID_CELLS} cells")
        # Offset attempts within slack (centred first).
        cw, ch = answer_size
        offsets = [((width - cw) // 2, (height - ch) // 2),
                   (0, 0), (width - cw, height - ch),
                   (width - cw, 0), (0, height - ch)]
        seen_offsets = set()
        for offset in offsets:
            if offset in seen_offsets:
                continue
            seen_offsets.add(offset)
            ideal, bbox, part_boxes = _render(
                answer, parts, width, height, scale, internal_symbol,
                internal_dot, color, connect, max_width_px,
                offset=offset)
            # Dot symbol is public if the answer OR any candidate
            # has dot ink: otherwise a wrong dotted answer could
            # not be drawn perfectly (wrong-perfect impossible).
            has_dots = bool(internal_dot) and any(
                _has_dot_ink(t) for t in cand_texts)
            prompt_dot = dot_symbol if has_dots else None
            # Display dot symbol for prompt text only: promised
            # only when the ANSWER itself has dot ink.  The
            # stored prompt_dot above is unchanged.
            answer_texts = ([p["answer"] for p in parts]
                            if parts else [answer])
            display_dot = (dot_symbol if any(
                _has_dot_ink(t) for t in answer_texts) else None)
            has_arabic_answer = any(_has_arabic(t)
                                    for t in answer_texts)
            has_non_arabic_answer = any(
                ch not in " \n" and ch not in _ARABIC_SET
                for t in answer_texts for ch in t)
            chosen = None
            for style, prompt, boiler in _prompt_texts(
                    question, width, height, symbol, display_dot,
                    bbox, ideal.n_filled, public_count, parts,
                    _connector_cells(parts, part_boxes)
                    if connect and parts else (),
                    scale=scale,
                    has_arabic_answer=has_arabic_answer,
                    has_non_arabic_answer=has_non_arabic_answer,
                    wraps=max_width_px is not None) :
                if not _boilerplate_leaks(answer, answer_type, parts,
                                          boiler):
                    chosen = (style, prompt)
                    break
            if chosen is None:
                last_error = ("answer leaks into every prompt "
                              "boilerplate form")
                continue
            style, prompt = chosen
            # Ambiguity: rendered candidate ideals pairwise distinct.
            rendered: Dict[Drawing, str] = {ideal: answer}
            ambiguous = None
            for text in cand_texts:
                if text == answer:
                    continue
                try:
                    cand_ideal, _, _ = _render(
                        text, candidate_parts_map[text], width, height,
                        scale, internal_symbol, internal_dot, color,
                        connect, max_width_px, offset=offset)
                except ValueError:
                    cand_ideal, _, _ = _render(
                        text, candidate_parts_map[text], width, height,
                        scale, internal_symbol, internal_dot, color,
                        connect, max_width_px)
                if cand_ideal in rendered:
                    ambiguous = (rendered[cand_ideal], text)
                    break
                rendered[cand_ideal] = text
            if ambiguous:
                raise CustomSpecError(
                    f"ambiguous encoding: {ambiguous[0]!r} and "
                    f"{ambiguous[1]!r} encode to the identical "
                    f"drawing in this grid; change the answer, "
                    f"candidates, symbol/dot_symbol, or grid")
            return _finish_task(
                norm=norm, question=question, answer=answer,
                answer_type=answer_type, parts=parts, symbol=symbol,
                dot_symbol=dot_symbol, prompt_dot=prompt_dot,
                internal_symbol=internal_symbol,
                internal_dot=internal_dot, color=color, scale=scale,
                width=width, height=height, ideal=ideal, bbox=bbox,
                part_boxes=part_boxes, prompt=prompt, style=style,
                cand_texts=cand_texts,
                candidate_parts_map=candidate_parts_map,
                max_width_px=max_width_px, public_count=public_count,
                allow_leak=allow_leak, connect=connect,
                certify=certify)
    # No attempt avoided a boilerplate/metadata leak.
    hint = ""
    if answer_type == "number" or (parts and any(
            p["answer_type"] == "number" for p in parts)):
        hint = (" A numeric answer coinciding with the grid size, "
                "bounding box, or filled count leaks through the "
                "prompt metadata: change width/height/scale, or set "
                "public_count=false if the filled count is the "
                "coincidence.")
    raise CustomSpecError(
        f"cannot build a leak-free prompt: {last_error}.{hint}")


def _finish_task(**kw) -> CustomTask:
    ideal: Drawing = kw["ideal"]
    width, height, scale = kw["width"], kw["height"], kw["scale"]
    color = kw["color"]
    rules = _private_rules(ideal, color)
    symbols = tuple(sorted({kw["internal_symbol"]} |
                           ({kw["internal_dot"]}
                            if kw["internal_dot"] and kw["prompt_dot"]
                            else set())))
    unique, method = False, "custom-construction"
    detail = ("ideal correct by construction from the supplied "
              "known answer; semantic uniqueness by caller-asserted "
              "single correct answer + injective glyph composition "
              "on normalized answers (ambiguous encodings rejected "
              "at input); private constraints pin the ideal; public "
              "conditions alone do not (see engine/custom.py)")
    if kw["allow_leak"]:
        detail += ("; WARNING answer allowed in question "
                   "(allow_answer_in_question=true): recognition, "
                   "not recall/reasoning, weaker measurement")
    if kw["certify"]:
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
    canonical = json.dumps(
        {k: v for k, v in kw["norm"].items()
         if k != "candidate_parts"},
        sort_keys=True, ensure_ascii=False, default=str)
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    task = Task(
        task_id=f"custom-{digest[:12]}",
        seed=int(digest[:8], 16) % 1_000_000_000,
        width=width, height=height,
        shape_kind="irregular", symbol_mode="constrained",
        allowed_symbols=symbols, allowed_colors=(color,),
        rules=rules, ideal=ideal,
        description=(f"CUSTOM {kw['answer_type']} "
                     f"answer={kw['answer']!r} scale={scale} "
                     f"bbox={kw['bbox']}"),
        prompt=kw["prompt"], unique=unique,
        uniqueness_method=method, uniqueness_detail=detail,
        position_rule_fraction=0.0, global_only_unique=unique)
    task_obj = CustomTask(
        task=task, kind="custom", question=kw["question"],
        answer_text=kw["answer"], candidates=tuple(kw["cand_texts"]),
        symbol=kw["symbol"], dot_symbol=kw["prompt_dot"],
        internal_symbol=kw["internal_symbol"],
        internal_dot=kw["internal_dot"] if kw["prompt_dot"] else None,
        color=color, scale=scale, bbox=kw["bbox"],
        public_count=kw["public_count"],
        spec=kw["norm"], answer_type=kw["answer_type"],
        parts=tuple(kw["parts"]) if kw["parts"] else None,
        connect=kw["connect"], leak_allowed=kw["allow_leak"],
        prompt_style=kw["style"],
        part_bboxes=tuple(kw["part_boxes"]),
        _candidate_parts=kw["candidate_parts_map"],
        _max_width_px=kw["max_width_px"])
    leaks = custom_leak_check(task_obj)
    if leaks and not kw["allow_leak"]:
        raise CustomSpecError(f"generated prompt leaks: {leaks}")
    if any("ideal row" in leak for leak in leaks):
        raise CustomSpecError(f"generated prompt leaks: {leaks}")
    return task_obj


def generate_custom_tasks(
        specs: Sequence[Union[Dict[str, object], str]],
        *, certify: bool = True) -> List[CustomTask]:
    """Build a finite custom test (list of specs) jointly.

    Each item is validated independently; duplicate questions in
    one test are rejected (a repeated question with a different
    answer would make the test itself ambiguous).
    """
    tasks = [generate_custom_task(s, certify=certify) for s in specs]
    seen: Dict[str, str] = {}
    for task in tasks:
        if task.question in seen and \
                seen[task.question] != task.answer_text:
            raise CustomSpecError(
                f"question {task.question!r} appears with two "
                f"different answers in one test")
        seen[task.question] = task.answer_text
    return tasks


def load_custom_tasks(path: Union[str, Path],
                      *, certify: bool = True) -> List[CustomTask]:
    """Load a JSON file: one spec object, a list of specs, or
    ``{"items": [spec, ...]}``.  Always returns a list."""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if isinstance(data, dict) and set(data) == {"items"}:
        data = data["items"]
    if isinstance(data, dict):
        data = [data]
    if not isinstance(data, list):
        raise CustomSpecError(
            "custom file must contain a spec object, a list of "
            "specs, or {\"items\": [...]}")
    return generate_custom_tasks(data, certify=certify)


def load_custom_task(path: Union[str, Path],
                     *, certify: bool = True) -> CustomTask:
    """Load a JSON file containing exactly one spec object."""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(data, dict) or set(data) == {"items"}:
        raise CustomSpecError(
            "custom file must contain exactly one spec object "
            "(use load_custom_tasks for a test file)")
    return generate_custom_task(data, certify=certify)
