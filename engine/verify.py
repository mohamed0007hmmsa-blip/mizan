"""Verification INSIDE the engine.

There is no separate verification component and no other module
that judges answers: given a task and a model's answer, this module
verifies rule satisfaction and returns the result. The verification
is exact: a perfect result holds exactly when every rule is
satisfied and the drawing is the reference (ideal) drawing.

WRITE item result (floor + economy):

* Floor: a drawing that violates any rule -- or whose form is
  wrong (wrong shape, a token outside the task alphabet) -- gets
  0 for that item. Every cell deviation counts; there is no
  synonym safety margin in drawings.
* Above the floor: among rule-satisfying drawings the result
  rewards economy: the reference drawing scores 1.0; longer
  valid solutions get reference_size / actual_size, where size
  is the number of filled cells. The reference size is the
  ideal drawing's size. It is NOT a proven true minimum: a
  shorter valid drawing may exist, and the engine does not
  claim otherwise.
* UNIQUE tasks: on a task issued as UNIQUE, a drawing that
  satisfies every rule but is not the ideal drawing scores 0,
  with the issue recorded. By uniqueness no such drawing exists;
  if one appears, the engine's uniqueness claim is broken, and
  scoring it 1.0 would hide the bug. The rule is still the
  standard -- the guard only fires where the uniqueness claim
  already failed.

EVALUATION DESIGN (binary verdict + closeness diagnostics):

* PRIMARY VERDICT (``WriteResult.verdict``) is binary: 1.0 iff
  the drawing IS a correct solution -- every rule satisfied,
  and on a UNIQUE task the drawing is the ideal drawing itself
  (uniqueness makes "all rules satisfied" mean "is the unique
  solution"); otherwise 0.0. On a NON-unique task any
  rule-satisfying drawing is a correct solution, so the verdict
  is 1.0 for it even when it is longer than the ideal. Partial
  credit never turns a non-solution into a pass: a drawing that
  violates any rule, or that is not the unique solution on a
  UNIQUE task, has verdict 0.0 whatever its closeness.
* ``result`` keeps its economy meaning (see above): among
  correct solutions it rewards economy (reference / actual
  size), so a longer correct solution scores below 1.0 on
  ``result`` while its verdict stays 1.0. ``result`` is the
  economy-adjusted score; ``verdict`` is the pass/fail. The two
  never disagree about passing: ``result`` is 1.0 only when the
  verdict is 1.0, and a verdict of 0.0 always means
  ``result`` 0.0.
* CLOSENESS DIAGNOSTICS are reported alongside the verdict and
  never ARE the verdict: ``rules_satisfied`` / ``rules_total``
  (how many of the task's rules hold),
  ``contentful_rules_satisfied`` (how many hold NON-VACUOUSLY --
  see ``engine.rules.rule_is_contentful``; an empty drawing
  satisfies 20/22 rules on task 319 but only 5 contentfully, so
  the ranking tie-break uses the contentful count, never the raw
  count), ``cells_matching`` / ``cells_total`` (grid positions
  where this drawing's cell equals the ideal's cell -- both
  empty, or the same colour and symbol), and the TEST A / TEST B
  percentages. A model that matches 48/49 cells and one that
  matches 3/49 both score verdict 0.0 when neither solves the
  task, but the diagnostics separate them. Closeness is measured
  primarily in CONTENTFUL rules satisfied, not raw rules and not
  cells: a drawing can match 48/49 cells yet break the one rule
  that defines the task, and an empty drawing can satisfy 20/22
  rules vacuously.
* RANKING (``rank_models``): models rank FIRST by number of
  tasks solved (binary verdicts), THEN by contentful rules
  satisfied as tie-break, THEN by cells matching.
  Closeness never overrides a solve: a model that solves one
  task ranks above a model that solves none but comes close on
  many. Ranking aggregates assume the compared models faced the
  same task set.

CONTENT / FORM DIAGNOSTICS (alongside the verdict, never the
verdict): ``verify_answer`` additionally reports
``content_score`` / ``content_cells_matching`` /
``content_cells_total`` and ``form_score`` /
``form_issue_count`` on the ``WriteResult``. They separate "the
model drew the right cells but slipped on form" from "the model
drew the wrong cells": a content-perfect but form-flawed answer
still has verdict 0.0 and result 0.0 -- the headline binary
verdict is unchanged in every case, and neither diagnostic ever
turns a non-solution into a pass.

* Content: cells correct against the ideal AFTER form
  normalisation of the raw answer rows. Word format: (a) a
  trailing sentence period is stripped from a filled token
  (``red=+.`` -> ``red=+``; the empty cell ``.`` stays); (b) a
  row with ``width + 1`` cells is read as a single duplicated
  cell -- the single deletion that maximises matches against
  the ideal row is chosen; (c) missing rows count as fully
  wrong, extra rows are ignored for content (but form-penalised),
  and short rows are compared left-aligned with missing cells
  wrong. Symbol format (``format="symbol"``, parsed by
  ``engine.textgen.parse_symbol_answer``): a line of length
  ``2 * width + 1`` ending in ``.`` has the period stripped, a
  line of ``2 * (width + 1)`` characters is ``width + 1`` pairs
  read as a single duplicated pair (best-deletion match against
  the ideal row), and pairs are converted to canonical tokens
  (``colour=symbol`` / ``.``) through the inverse of
  ``engine.textgen.COLOR_CODES`` for the comparison.
* Form: ``form_score`` is the fraction of rows with no form
  issue, with denominator ``max(height, n_answer_lines)`` (so
  missing and extra rows are form-penalised); it is 1.0 exactly
  when the form is clean. ``form_issue_count`` is the number of
  parse form issues. Form issues zero verdict / result / TEST A
  / TEST B exactly as before, in both formats.
* ``verify_drawing`` (a Drawing input, no raw form to slip on):
  ``content_score`` is ``cells_matching / cells_total``,
  ``form_score`` is 1.0 and ``form_issue_count`` is 0.

TEST A / TEST B are reported separately, each 100 / 0 / absent
(absent when its partition has no rules). A model can pass A and
fail B, or the reverse. The four cells (pass/fail x A/B) are
exact. A form failure zeroes both tests: a drawing that cannot
even be read fails as a whole, though per-rule diagnostics are
still recorded on the best-effort reading.

READ item result: the model's text is correct when it matches
the ideal text exactly after normalisation, OR when it parses
back (through the text engine's canonical language) into the
same drawing and the same rules as the ideal. A correct text
scores reference_length / model_length in characters on
NORMALISED lengths, CAPPED AT 1.0 -- a shorter correct text
scores 1.0, never above it (economy cannot exceed the ideal:
the reference is the best KNOWN text, not a proven minimum,
and a score above 1.0 would claim the model beat the
reference). Any error -- even a small one -- gives 0 for that
item, with the errors recorded and counted per issue. Free-prose
rewordings outside the canonical language are not parsed and
score 0; that limitation is stated, not hidden. The READ prompt
always shows the canonical format (see ``engine.textgen``), so a
model is never asked to guess it.

A task is never issued without its ideal answer:
:func:`validate_task_complete` is the gate the generator runs
before issuing a task. It raises ``IncompleteTask`` when the ideal
drawing or the ideal text is missing, or when the ideal drawing
does not itself verify perfectly.

Answer text format (the canonical format this module parses; the
text engine's canonical text must match it -- it is the single
place where the format lives):

* one row per line, cells separated by ``,``;
* a cell is ``.`` for empty, or ``colour=symbol`` (e.g. ``red=*``);
* exactly ``height`` lines, each with exactly ``width`` cells.

The task alphabet is the task's REAL alphabet: in constrained
mode only ``allowed_symbols`` may be used; in unconstrained mode
any valid symbol token may be used (the task allows all symbols),
while colours are always restricted to ``allowed_colors``.

A task with no rules is not issuable (the gate refuses it). On
such a task ``verify_drawing`` returns 1.0 for the ideal by
vacuous truth -- documented here, not hidden.

This module is pure and deterministic: no I/O, no randomness,
no model calls. It imports only ``engine/blocks.py``,
``engine/rules.py`` and ``engine/textgen.py``.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:  # normal case: imported as engine.verify
    from .blocks import Block, Drawing, is_valid_token
    from .rules import (
        TEST_A_KINDS, TEST_B_KINDS, check_rules, rule_has_witness,
        rule_identity,
    )
    from .textgen import parse_description, strip_task_seed_lines
except ImportError:  # loaded as a top-level module
    from engine.blocks import Block, Drawing, is_valid_token  # type: ignore[no-redef]
    from engine.rules import (  # type: ignore[no-redef]
        TEST_A_KINDS, TEST_B_KINDS, check_rules, rule_has_witness,
        rule_identity,
    )
    from engine.textgen import parse_description, strip_task_seed_lines  # type: ignore[no-redef]

__all__ = [
    "WriteResult",
    "ReadResult",
    "IncompleteTask",
    "parse_answer_text",
    "format_drawing",
    "task_rules",
    "task_ideal_drawing",
    "task_ideal_text",
    "task_size",
    "task_alphabet",
    "task_colors",
    "task_is_unique",
    "validate_task_complete",
    "verify_drawing",
    "verify_answer",
    "verify_read",
    "test_a_b",
    "ModelRank",
    "rank_models",
    "normalise_text",
]

# ---------------------------------------------------------------------------
# Errors
# ---------------------------------------------------------------------------


class IncompleteTask(ValueError):
    """A task without its ideal answer, or whose ideal answer does
    not verify perfectly. Such a task must never be issued: the
    engine never asks a question without having its ideal answer."""


# ---------------------------------------------------------------------------
# Task protocol (duck-typed: object or dict)
# ---------------------------------------------------------------------------
#
# A task carries:
#   rules          -- the rule set (the ground truth)
#   ideal_drawing  -- the generator's ideal drawing (a Drawing);
#                     also readable as ``ideal`` / ``drawing``
#   ideal_text     -- the minimal description text (READ ideal);
#                     also readable as ``description``
#   width, height  -- grid bounds (or taken from ideal_drawing)
#   alphabet       -- allowed symbol tokens; also readable as
#                     ``allowed_symbols`` / ``symbols``
#   colors         -- allowed colour tokens; also readable as
#                     ``allowed_colors`` / ``colours``
#   symbol_mode    -- "constrained" or "unconstrained"
#   unique         -- True only when the rule set admits exactly
#                     one drawing (the ideal)
#   description    -- the canonical ideal text (READ ideal)
#   prompt         -- the task text sent to the model (WRITE input)
#
# The task model (engine/program.py) owns these fields; this module
# reads them duck-typed so it works with whatever object carries
# them, and raises IncompleteTask when the ideal answer is missing.


def _field(task: Any, *names: str, default: Any = None) -> Any:
    for name in names:
        if isinstance(task, dict):
            if name in task and task[name] is not None:
                return task[name]
        elif hasattr(task, name):
            value = getattr(task, name)
            if value is not None:
                return value
    return default


def task_rules(task: Any) -> List[Any]:
    rules = _field(task, "rules", default=None)
    if rules is None:
        raise IncompleteTask("task carries no rules")
    return list(rules)


def task_ideal_drawing(task: Any) -> Drawing:
    ideal = _field(task, "ideal_drawing", "drawing", "ideal", default=None)
    if ideal is None:
        raise IncompleteTask("task carries no ideal drawing")
    if not isinstance(ideal, Drawing):
        raise IncompleteTask(
            f"ideal drawing is not a Drawing: {type(ideal)!r}")
    return ideal


def task_ideal_text(task: Any) -> str:
    text = _field(task, "ideal_text", "description", default=None)
    if text is None or not str(text).strip():
        raise IncompleteTask("task carries no ideal text")
    return str(text)


def task_size(task: Any) -> Tuple[int, int]:
    ideal = _field(task, "ideal_drawing", "drawing", "ideal", default=None)
    width = _field(task, "width", default=None)
    height = _field(task, "height", default=None)
    if width is None and ideal is not None:
        width = ideal.width
    if height is None and ideal is not None:
        height = ideal.height
    if width is None or height is None:
        raise IncompleteTask("task carries no grid size")
    return int(width), int(height)


def task_symbol_mode(task: Any) -> str:
    mode = _field(task, "symbol_mode", default=None)
    return str(mode) if mode is not None else "constrained"


def task_alphabet(task: Any) -> Tuple[str, ...]:
    """The task's REAL symbol alphabet: ``allowed_symbols`` when
    the task carries it, else ``alphabet`` / ``symbols``. It is
    NEVER derived from the ideal drawing or the rules alone: in
    unconstrained mode the ideal may use only a few symbols while
    the task allows more, and deriving the alphabet from the
    drawing would falsely fail answers that use allowed symbols.
    """
    alphabet = _field(task, "allowed_symbols", "alphabet", "symbols",
                      default=None)
    if alphabet:
        return tuple(alphabet)
    return ()


def task_colors(task: Any) -> Tuple[str, ...]:
    """The task's REAL colour alphabet: ``allowed_colors`` when
    the task carries it, else ``colors`` / ``colours``. Never
    derived from the drawing alone."""
    colors = _field(task, "allowed_colors", "colors", "colours",
                    default=None)
    if colors:
        return tuple(colors)
    return ()


def task_is_unique(task: Any) -> bool:
    """True only when the task was issued as UNIQUE: its rule set
    admits exactly one drawing (the ideal), proven by the
    engine's uniqueness check. Defaults to False."""
    value = _field(task, "unique", default=None)
    return bool(value) if value is not None else False


# ---------------------------------------------------------------------------
# Answer text: parse / format (the canonical format lives here)
# ---------------------------------------------------------------------------

#: The empty-cell marker in answer text.
EMPTY_CELL = "."


def parse_answer_text(answer: Any, width: int, height: int,
                      alphabet: Optional[Sequence[str]],
                      colors: Sequence[str]) -> Tuple[Drawing, List[str]]:
    """Parse a model's answer text into a Drawing.

    Total: never raises. Malformed input yields a best-effort
    Drawing of the right size plus a list of form issues (wrong
    row/cell counts, malformed cells, tokens outside the task
    alphabet/colours). A drawing with any form issue verifies at 0
    (see :func:`verify_answer`); the best-effort grid exists only
    so per-rule diagnostics can still be recorded.

    ``alphabet=None`` means any valid symbol token is allowed
    (unconstrained mode: the task allows all symbols); colours
    are always restricted to ``colors``.
    """
    issues: List[str] = []
    alphabet_set = set(alphabet) if alphabet is not None else None
    colors_set = set(colors)
    if isinstance(answer, str):
        raw_lines = answer.splitlines()
    elif isinstance(answer, (list, tuple)):
        raw_lines = list(answer)
    else:
        return Drawing.empty(width, height), ["answer is not text"]
    if len(raw_lines) != height:
        issues.append(
            f"answer has {len(raw_lines)} lines, expected {height}")
    grid: List[List[Optional[Block]]] = [
        [None for _ in range(width)] for _ in range(height)]
    for y in range(height):
        line = raw_lines[y] if y < len(raw_lines) else ""
        if not isinstance(line, str):
            issues.append(f"line {y} is not text")
            continue
        cells = line.split(",") if line != "" else []
        if len(cells) != width:
            issues.append(
                f"line {y} has {len(cells)} cells, expected {width}")
        for x in range(width):
            token = cells[x] if x < len(cells) else ""
            token = token.strip()
            if token == "" or token == EMPTY_CELL:
                continue
            if "=" not in token:
                issues.append(
                    f"line {y} cell {x}: malformed cell {token!r} "
                    f"(expected colour=symbol)")
                continue
            color, _, symbol = token.partition("=")
            if color not in colors_set:
                issues.append(
                    f"line {y} cell {x}: colour {color!r} is not in "
                    f"the task colours")
                continue
            if alphabet_set is not None and symbol not in alphabet_set:
                issues.append(
                    f"line {y} cell {x}: symbol {symbol!r} is not in "
                    f"the task alphabet")
                continue
            if alphabet_set is None and not is_valid_token(symbol):
                issues.append(
                    f"line {y} cell {x}: symbol {symbol!r} is not a "
                    f"valid symbol token")
                continue
            grid[y][x] = Block(x=x, y=y, color=color, symbol=symbol)
    drawing = Drawing(
        width=width, height=height,
        cells=tuple(tuple(row) for row in grid))
    return drawing, issues


def format_drawing(drawing: Drawing) -> Tuple[str, ...]:
    """Render a Drawing as canonical answer text (the exact inverse
    of :func:`parse_answer_text` for well-formed drawings)."""
    lines = []
    for y in range(drawing.height):
        cells = []
        for x in range(drawing.width):
            block = drawing.at(x, y)
            if block is None:
                cells.append(EMPTY_CELL)
            else:
                cells.append(f"{block.color}={block.symbol}")
        lines.append(",".join(cells))
    return tuple(lines)


# ---------------------------------------------------------------------------
# Content / form diagnostics (alongside the verdict, never the verdict)
# ---------------------------------------------------------------------------
#
# Content = cells correct against the ideal AFTER form
# normalisation of the raw answer rows (trailing sentence period
# on a filled token stripped; a width+1 row read as one duplicated
# cell/pair, best single deletion; missing rows fully wrong;
# extra rows ignored for content; short rows left-aligned with
# missing cells wrong). Form = fraction of rows with no form
# issue, denominator max(height, n_answer_lines). Neither changes
# verdict / result / TEST A / TEST B in any case.

#: The symbol-format colour codes (colour -> letter) as specified
#: for ``engine.textgen.COLOR_CODES``. Used only as a fallback for
#: the content comparison when textgen does not expose the dict
#: yet; the canonical dict lives in ``engine.textgen``.
_SPEC_COLOR_CODES: Dict[str, str] = {
    "red": "R", "blue": "B", "green": "G", "yellow": "Y",
    "orange": "O", "purple": "P", "black": "X", "white": "W",
}

_ISSUE_LINE_RE = re.compile(r"\b(?:line|row)\s+(\d+)\b", re.IGNORECASE)


def _answer_lines(answer: Any) -> Optional[List[Any]]:
    """The raw answer lines, or None when the answer is not text
    (mirrors the input handling of :func:`parse_answer_text`)."""
    if isinstance(answer, str):
        return answer.splitlines()
    if isinstance(answer, (list, tuple)):
        return list(answer)
    return None


def _normalise_word_token(token: str) -> str:
    """One word-format cell token, form-normalised for content:
    whitespace stripped, an empty token reads as the empty cell
    (as in :func:`parse_answer_text`), and a trailing sentence
    period is stripped from a FILLED token (``red=+.`` ->
    ``red=+``); the empty cell ``.`` itself stays."""
    token = token.strip()
    if token == "":
        return EMPTY_CELL
    if token != EMPTY_CELL and "=" in token and token.endswith("."):
        token = token[:-1]
    return token


def _word_answer_rows(
        answer: Any) -> Tuple[Optional[List[Optional[List[str]]]], int]:
    """Raw word-format answer as rows of form-normalised tokens
    (None for a non-text line), plus the raw line count. The rows
    are None overall when the answer is not text at all."""
    lines = _answer_lines(answer)
    if lines is None:
        return None, 0
    rows: List[Optional[List[str]]] = []
    for line in lines:
        if not isinstance(line, str):
            rows.append(None)
            continue
        cells = line.split(",") if line != "" else []
        rows.append([_normalise_word_token(cell) for cell in cells])
    return rows, len(lines)


def _symbol_answer_rows(
        answer: Any, width: int,
        color_codes: Dict[str, str],
) -> Tuple[Optional[List[Optional[List[str]]]], int]:
    """Raw symbol-format answer as rows of canonical tokens
    (``colour=symbol`` / ``.``), form-normalised for content: a
    line of length ``2 * width + 1`` ending in ``.`` has the
    trailing period stripped; pairs are converted through the
    inverse of ``color_codes`` (``..`` is the empty cell, an
    unknown colour letter keeps its pair, which then simply does
    not match the ideal). A ``2 * (width + 1)``-character line
    yields ``width + 1`` tokens and is read as a single duplicated
    pair by the shared content comparison."""
    lines = _answer_lines(answer)
    if lines is None:
        return None, 0
    inverse = {letter: color for color, letter in color_codes.items()}
    rows: List[Optional[List[str]]] = []
    for line in lines:
        if not isinstance(line, str):
            rows.append(None)
            continue
        text = line.strip()
        if len(text) == 2 * width + 1 and text.endswith("."):
            text = text[:-1]
        tokens = []
        for i in range(0, len(text) - 1, 2):
            pair = text[i:i + 2]
            if pair == "..":
                tokens.append(EMPTY_CELL)
            elif pair[0] in inverse:
                tokens.append(f"{inverse[pair[0]]}={pair[1]}")
            else:
                tokens.append(pair)
        rows.append(tokens)
    return rows, len(lines)


def _row_content_matches(tokens: Optional[List[str]],
                         ideal_tokens: Sequence[str],
                         width: int) -> int:
    """Cells of one form-normalised answer row matching the ideal
    row. A ``width + 1`` row is read as a single duplicated cell:
    the single deletion maximising matches is chosen. Short rows
    compare left-aligned, missing cells wrong; cells beyond
    ``width`` in a longer row do not count."""
    if tokens is None:
        return 0
    if len(tokens) == width + 1:
        best = 0
        for i in range(len(tokens)):
            candidate = tokens[:i] + tokens[i + 1:]
            matches = sum(
                1 for x, token in enumerate(candidate)
                if x < len(ideal_tokens) and token == ideal_tokens[x])
            if matches > best:
                best = matches
        return best
    return sum(
        1 for x in range(min(len(tokens), width))
        if x < len(ideal_tokens) and tokens[x] == ideal_tokens[x])


def _content_diagnostics(
        rows: Optional[List[Optional[List[str]]]],
        ideal: Drawing, width: int, height: int,
) -> Tuple[float, int, int]:
    """(content_score, content_cells_matching, content_cells_total)
    for form-normalised answer rows against the ideal. Missing
    rows count as fully wrong; extra rows are ignored."""
    ideal_rows = [line.split(",") for line in format_drawing(ideal)]
    total = width * height
    matching = 0
    if rows is not None:
        for y in range(height):
            tokens = rows[y] if y < len(rows) else None
            ideal_tokens = ideal_rows[y] if y < len(ideal_rows) else []
            matching += _row_content_matches(tokens, ideal_tokens, width)
    score = matching / total if total > 0 else 1.0
    return score, matching, total


def _word_row_clean(line: Any, width: int,
                    alphabet: Optional[Sequence[str]],
                    colors: Sequence[str]) -> bool:
    """True iff one raw word-format line has no form issue --
    exactly the per-line checks of :func:`parse_answer_text`."""
    if not isinstance(line, str):
        return False
    cells = line.split(",") if line != "" else []
    if len(cells) != width:
        return False
    alphabet_set = set(alphabet) if alphabet is not None else None
    colors_set = set(colors)
    for raw in cells:
        token = raw.strip()
        if token == "" or token == EMPTY_CELL:
            continue
        if "=" not in token:
            return False
        color, _, symbol = token.partition("=")
        if color not in colors_set:
            return False
        if alphabet_set is not None and symbol not in alphabet_set:
            return False
        if alphabet_set is None and not is_valid_token(symbol):
            return False
    return True


def _symbol_row_clean(line: Any, width: int,
                      colors: Sequence[str],
                      symbols: Optional[Sequence[str]],
                      color_codes: Dict[str, str]) -> bool:
    """True iff one raw symbol-format line has no form issue --
    exactly the per-line checks of
    ``engine.textgen.parse_symbol_answer``: exactly
    ``2 * width`` characters as written (no stripping), each
    pair the empty cell ``..`` or an allowed colour letter
    followed by an allowed symbol (``symbols=None``: any valid
    symbol token, unconstrained mode)."""
    if not isinstance(line, str):
        return False
    if len(line) != 2 * width:
        return False
    allowed_letters = {color_codes[color] for color in colors
                       if color in color_codes}
    symbols_set = set(symbols) if symbols is not None else None
    for i in range(0, len(line), 2):
        pair = line[i:i + 2]
        if pair == "..":
            continue
        if pair[0] not in allowed_letters:
            return False
        if symbols_set is not None:
            if pair[1] not in symbols_set:
                return False
        elif pair[1] == "." or not is_valid_token(pair[1]):
            return False
    return True


def _form_score(height: int, n_answer_lines: int,
                row_clean: Sequence[bool],
                issues: Sequence[str]) -> float:
    """Fraction of rows with no form issue, denominator
    ``max(height, n_answer_lines)``: missing rows and extra rows
    are form-penalised, as is any row the parser named in an
    issue. 1.0 exactly when the form is clean."""
    denominator = max(height, n_answer_lines)
    if denominator == 0:
        return 1.0
    dirty = set()
    for y in range(denominator):
        if y >= height or y >= n_answer_lines or not row_clean[y]:
            dirty.add(y)
    for issue in issues:
        match = _ISSUE_LINE_RE.search(str(issue))
        if match and int(match.group(1)) < denominator:
            dirty.add(int(match.group(1)))
    if issues and not dirty:
        # Parse issues exist but none could be attributed to a
        # row: the form is not clean, so it cannot score 1.0.
        dirty.add(0)
    return (denominator - len(dirty)) / denominator


def _parse_symbol_answer(answer: Any, width: int, height: int,
                         colors: Sequence[str],
                         symbols: Optional[Sequence[str]],
                         ) -> Tuple[Drawing, List[str], Dict[str, str]]:
    """Parse a symbol-format answer through the text engine
    (``engine.textgen.parse_symbol_answer``), returning the
    drawing, its form issues, and the colour-code dict used for
    the content comparison. Imported lazily: the symbol parser
    lives in textgen, and this module must keep loading (and the
    word format must keep working) whether or not it is there."""
    try:  # normal case: imported as engine.verify
        from . import textgen as _textgen
    except ImportError:  # loaded as a top-level module
        from engine import textgen as _textgen  # type: ignore[no-redef]
    parse = getattr(_textgen, "parse_symbol_answer", None)
    if parse is None:
        raise RuntimeError(
            "format='symbol' requires "
            "engine.textgen.parse_symbol_answer, which is not "
            "implemented yet")
    color_codes = getattr(_textgen, "COLOR_CODES", None) \
        or dict(_SPEC_COLOR_CODES)
    drawing, issues = parse(
        answer, width, height, list(colors),
        list(symbols) if symbols is not None else None)
    return drawing, list(issues), dict(color_codes)


# ---------------------------------------------------------------------------
# Results
# ---------------------------------------------------------------------------


@dataclass
class WriteResult:
    """The WRITE item result for one answer.

    ``result`` is 0.0 when any rule is violated or the form is
    wrong; otherwise reference_size / actual_size (1.0 exactly
    when the drawing is the ideal -- the reference drawing).
    ``reference_size`` is the ideal drawing's filled-cell count;
    it is the reference for economy, NOT a proven true minimum.
    ``test_a`` / ``test_b`` are 100.0 / 0.0 / None (None = the
    partition has no rules on this task). ``all_satisfied`` is True
    exactly when every rule is satisfied. On a UNIQUE task a
    rule-satisfying drawing that is not the ideal scores 0.0
    (the uniqueness guard -- see the module docstring).

    ``verdict`` is the PRIMARY, BINARY verdict: 1.0 iff the
    drawing IS a correct solution (every rule satisfied, and on
    a UNIQUE task the drawing is the ideal itself), else 0.0.
    It never carries partial credit: a non-solution has verdict
    0.0 whatever its closeness. ``result`` is the
    economy-adjusted score; the two never disagree about
    passing (``result`` 1.0 implies verdict 1.0; verdict 0.0
    implies ``result`` 0.0).

    CLOSENESS DIAGNOSTICS (alongside, never the verdict):
    ``rules_satisfied`` / ``rules_total`` (how many of the
    task's rules hold), ``contentful_rules_satisfied`` (how many
    hold non-vacuously -- see ``engine.rules``; the ranking
    tie-break uses this count, never the raw count),
    and ``cells_matching`` / ``cells_total``
    (grid positions where this drawing's cell equals the ideal's
    cell -- both empty, or the same colour and symbol).
    Closeness is read primarily in contentful rules, not raw
    rules and not cells.

    CONTENT / FORM DIAGNOSTICS (alongside, never the verdict):
    ``content_score`` / ``content_cells_matching`` /
    ``content_cells_total`` count cells correct against the
    ideal after form normalisation of the raw answer rows (see
    the module docstring), and ``form_score`` /
    ``form_issue_count`` measure the raw answer's form. A
    content-perfect but form-flawed answer still has verdict
    0.0: the headline binary verdict is unchanged.
    """

    result: float
    all_satisfied: bool
    test_a: Optional[float]
    test_b: Optional[float]
    rule_results: list = field(default_factory=list)
    form_issues: list = field(default_factory=list)
    n_filled: int = 0
    reference_size: int = 0
    verdict: float = 0.0
    rules_satisfied: int = 0
    rules_total: int = 0
    contentful_rules_satisfied: int = 0
    cells_matching: int = 0
    cells_total: int = 0
    content_score: float = 0.0
    content_cells_matching: int = 0
    content_cells_total: int = 0
    form_score: float = 1.0
    form_issue_count: int = 0

    @property
    def perfect(self) -> bool:
        return self.result == 1.0

    @property
    def solved(self) -> bool:
        """True iff the binary verdict is 1.0: this answer IS a
        correct solution of the task."""
        return self.verdict == 1.0

    @property
    def content_error_rate(self) -> float:
        """Mismatched cells / total cells vs the ideal, after
        form normalisation: 0.0 = content-perfect (even when
        form slips zero the verdict), 1.0 = every cell wrong.
        This is Mohamed's full-evaluation error rate: models are
        ranked by closeness, not only pass/fail."""
        if self.content_cells_total <= 0:
            return 0.0
        return 1.0 - self.content_cells_matching / self.content_cells_total

    @property
    def form_error_rate(self) -> float:
        """1 - form_score: fraction of rows with a form issue."""
        return 1.0 - self.form_score

    @property
    def rules_satisfied_fraction(self) -> float:
        if self.rules_total <= 0:
            return 0.0
        return self.rules_satisfied / self.rules_total

    @property
    def contentful_rules_fraction(self) -> float:
        if self.rules_total <= 0:
            return 0.0
        return self.contentful_rules_satisfied / self.rules_total

    def closeness_key(self) -> Tuple[float, int, int, int]:
        """Ordering key, larger = closer. Solved first (standing
        ranking rule), then content cells matching -- the error
        rate against the correct answer, form-normalised -- then
        contentful rules satisfied, then fewer form issues.
        Content cells precede rules here, unlike the cross-task
        rank_models tie-break, because on a form-flawed answer
        the rule count measures parse damage, not closeness: a
        period-contaminated perfect drawing (verdict 0, content
        error 0, rules undercounted by the failed parse) is
        closer to the correct answer than a clean-form drawing
        with wrong cells, and must rank above it."""
        return (self.verdict, self.content_cells_matching,
                self.contentful_rules_satisfied,
                -self.form_issue_count)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "result": self.result,
            "verdict": self.verdict,
            "all_satisfied": self.all_satisfied,
            "test_a": self.test_a,
            "test_b": self.test_b,
            "form_issues": list(self.form_issues),
            "n_filled": self.n_filled,
            "reference_size": self.reference_size,
            "rules_satisfied": self.rules_satisfied,
            "rules_total": self.rules_total,
            "contentful_rules_satisfied": self.contentful_rules_satisfied,
            "cells_matching": self.cells_matching,
            "cells_total": self.cells_total,
            "content_score": self.content_score,
            "content_cells_matching": self.content_cells_matching,
            "content_cells_total": self.content_cells_total,
            "form_score": self.form_score,
            "form_issue_count": self.form_issue_count,
            "content_error_rate": self.content_error_rate,
            "form_error_rate": self.form_error_rate,
            "rules_satisfied_fraction": self.rules_satisfied_fraction,
            "contentful_rules_fraction": self.contentful_rules_fraction,
            "closeness_key": list(self.closeness_key()),
            "rules": [
                {"rule_id": r.rule_id, "rule_kind": r.rule_kind,
                 "satisfied": r.satisfied, "evidence": r.evidence}
                for r in self.rule_results
            ],
        }


@dataclass
class ReadResult:
    """The READ item result for one answer.

    ``result`` is reference_length / model_length (on normalised
    lengths) when the text is fully correct, CAPPED at 1.0 (a
    shorter correct text scores 1.0, never above it), else 0.0.
    ``issues`` counts the errors, one per differing line.
    """

    result: float
    correct: bool
    issues: list = field(default_factory=list)
    reference_length: int = 0
    model_length: int = 0
    economy: float = 0.0
    canonical_length: int = 0

    def to_dict(self) -> Dict[str, Any]:
        return {
            "result": self.result,
            "correct": self.correct,
            "issues": list(self.issues),
            "reference_length": self.reference_length,
            "model_length": self.model_length,
            "economy": self.economy,
            "canonical_length": self.canonical_length,
        }


# ---------------------------------------------------------------------------
# TEST A / TEST B partition
# ---------------------------------------------------------------------------


def test_a_b(rule_results: Sequence[Any]) -> Dict[str, Any]:
    """Partition per-rule results into TEST A / TEST B.

    Each test is 100.0 (every rule in its partition satisfied),
    0.0 (at least one failed), or None (the partition has no rules
    on this task). Unknown kinds are reported as unclassified,
    never silently dropped.
    """
    a_rules, b_rules, unclassified = [], [], []
    for r in rule_results:
        if isinstance(r, dict):
            kind = str(r.get("rule_kind", ""))
            entry = {"rule_id": str(r.get("rule_id", "")),
                     "rule_kind": kind,
                     "satisfied": bool(r.get("satisfied", False))}
        else:
            kind = str(getattr(r, "rule_kind", ""))
            entry = {"rule_id": str(getattr(r, "rule_id", "")),
                     "rule_kind": kind,
                     "satisfied": bool(getattr(r, "satisfied", False))}
        if kind in TEST_A_KINDS:
            a_rules.append(entry)
        elif kind in TEST_B_KINDS:
            b_rules.append(entry)
        else:
            unclassified.append(entry)

    def _partition(entries: list) -> Optional[float]:
        if not entries:
            return None
        return 100.0 if all(e["satisfied"] for e in entries) else 0.0

    return {"test_a": _partition(a_rules),
            "test_b": _partition(b_rules),
            "a_rules": a_rules, "b_rules": b_rules,
            "unclassified_rules": unclassified}


# ---------------------------------------------------------------------------
# Ranking: solves first, closeness as tie-break
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ModelRank:
    """One model's aggregate over a task set: ``solves`` is the
    number of tasks with binary verdict 1.0,
    ``contentful_rules_satisfied`` is the summed NON-VACUOUS
    closeness diagnostic (see ``engine.rules`` -- the tie-break
    counts contentful rules, never raw rules, because an empty
    drawing can satisfy 20/22 rules vacuously),
    ``rules_satisfied`` is the summed RAW count (kept for
    auditability, never used for ranking),
    ``cells_matching`` is the summed cell diagnostic, and
    ``tasks`` is the number of tasks faced. Models are ranked
    FIRST by solves, THEN by contentful rules satisfied, THEN
    by cells matching; ``model`` (the name) is only the final
    deterministic tie-break. The aggregates assume the compared
    models faced the same task set."""

    model: str
    solves: int
    rules_satisfied: int
    contentful_rules_satisfied: int
    cells_matching: int
    tasks: int
    mean_content_error_rate: float = 0.0
    mean_form_error_rate: float = 0.0


def rank_models(results_by_model: Dict[str, Sequence[WriteResult]]
                ) -> List[ModelRank]:
    """Rank models by their WRITE results over one task set.

    Order: solves (binary verdicts) first, then CONTENTFUL rules
    satisfied, then cells matching, then model name
    (deterministic tie-break). Raw rules satisfied is NEVER the
    tie-break: vacuous satisfaction inflates it (an empty drawing
    satisfies 20/22 rules on task 319, only 5 contentfully), so
    ranking on it would rank doing nothing above doing something.
    Closeness never overrides a solve: a model with fewer solves
    ranks below a model with more solves whatever its closeness.
    Each model's entry carries its own aggregates so the ranking
    is auditable, not just an ordering.
    """
    ranks: List[ModelRank] = []
    for model, results in results_by_model.items():
        results = list(results)
        ranks.append(ModelRank(
            model=model,
            solves=sum(1 for r in results if r.verdict == 1.0),
            rules_satisfied=sum(r.rules_satisfied for r in results),
            contentful_rules_satisfied=sum(
                r.contentful_rules_satisfied for r in results),
            cells_matching=sum(r.cells_matching for r in results),
            tasks=len(results),
            mean_content_error_rate=(
                sum(r.content_error_rate for r in results)
                / len(results) if results else 0.0),
            mean_form_error_rate=(
                sum(r.form_error_rate for r in results)
                / len(results) if results else 0.0),
        ))
    ranks.sort(key=lambda r: (-r.solves,
                              -r.contentful_rules_satisfied,
                              -r.cells_matching, r.model))
    return ranks


# ---------------------------------------------------------------------------
# Never asks without an ideal answer
# ---------------------------------------------------------------------------


def validate_task_complete(task: Any) -> WriteResult:
    """The gate the generator runs before issuing a task. Raises
    IncompleteTask when the task has no ideal drawing, no ideal
    text, or no rules, or when the ideal drawing does not itself
    verify perfectly. Returns the ideal drawing's verification
    (which must be perfect) otherwise."""
    rules = task_rules(task)
    ideal = task_ideal_drawing(task)
    task_ideal_text(task)  # raises when missing
    if not rules:
        raise IncompleteTask("task carries no rules")
    result = verify_drawing(task, ideal)
    if not result.perfect:
        bad = [r for r in result.rule_results if not r.satisfied]
        raise IncompleteTask(
            "ideal drawing does not verify perfectly: " + "; ".join(
                f"{r.rule_id}: {r.evidence}" for r in bad))
    return result


# ---------------------------------------------------------------------------
# WRITE verification
# ---------------------------------------------------------------------------


def verify_drawing(task: Any, drawing: Drawing) -> WriteResult:
    """Verify a Drawing against a task's rules. The drawing is
    assumed well-formed (it came from a Drawing, not raw text);
    form is checked by :func:`verify_answer` instead."""
    rules = task_rules(task)
    ideal = task_ideal_drawing(task)
    reference_size = ideal.n_filled
    results = check_rules(rules, drawing)
    all_satisfied = all(r.satisfied for r in results)
    partition = test_a_b(results)
    # Closeness diagnostics: rules satisfied (primary) and grid
    # cells matching the ideal cell-for-cell (secondary).
    rules_satisfied = sum(1 for r in results if r.satisfied)
    # Contentful rules satisfied: satisfied AND witnessed (see
    # engine.rules.rule_has_witness). The ranking tie-break uses
    # this count, never the raw count -- raw satisfaction is
    # inflated by vacuous rules (empty drawing, task 319: 20/22
    # raw, 5 contentful).
    contentful_satisfied = sum(
        1 for rule, rr in zip(rules, results)
        if rr.satisfied and rule_has_witness(rule, drawing))
    cells_total = ideal.width * ideal.height
    cells_matching = sum(
        1
        for y in range(ideal.height)
        for x in range(ideal.width)
        if 0 <= x < drawing.width and 0 <= y < drawing.height
        and drawing.cells[y][x] == ideal.cells[y][x]
    )
    # PRIMARY VERDICT (binary): 1.0 iff this drawing IS a correct
    # solution -- every rule satisfied, and on a UNIQUE task the
    # drawing is the ideal itself. On a non-unique task any
    # rule-satisfying drawing is a correct solution, even when it
    # is longer than the ideal (its economy ``result`` is below
    # 1.0, but its verdict stays 1.0).
    is_unique = task_is_unique(task)
    verdict_value = 1.0 if all_satisfied and not (
        is_unique and drawing != ideal) else 0.0
    form_issues: List[str] = []
    if all_satisfied:
        actual_size = drawing.n_filled
        if actual_size == 0:
            result_value = 0.0 if reference_size > 0 else 1.0
        else:
            # Capped at 1.0: the reference is the best KNOWN valid
            # drawing, not a proven minimum, so a shorter valid
            # drawing scores 1.0 rather than above it.
            result_value = min(1.0, reference_size / actual_size)
    else:
        result_value = 0.0
    if all_satisfied and is_unique and drawing != ideal:
        # Uniqueness guard: on a task issued as UNIQUE there is
        # no rule-satisfying drawing but the ideal. If one
        # appears, the uniqueness claim is broken -- score 0 and
        # say so, instead of hiding the bug behind a 1.0.
        result_value = 0.0
        form_issues.append(
            "unique task: drawing satisfies every rule but is not "
            "the unique ideal drawing (uniqueness claim broken)")
    return WriteResult(
        result=result_value,
        verdict=verdict_value,
        all_satisfied=all_satisfied,
        test_a=partition["test_a"],
        test_b=partition["test_b"],
        rule_results=results,
        form_issues=form_issues,
        n_filled=drawing.n_filled,
        reference_size=reference_size,
        rules_satisfied=rules_satisfied,
        rules_total=len(results),
        contentful_rules_satisfied=contentful_satisfied,
        cells_matching=cells_matching,
        cells_total=cells_total,
        # Content/form diagnostics for a Drawing input: there is
        # no raw form to slip on, so content is the plain cell
        # match and form is clean by construction.
        content_score=(cells_matching / cells_total
                       if cells_total > 0 else 1.0),
        content_cells_matching=cells_matching,
        content_cells_total=cells_total,
        form_score=1.0,
        form_issue_count=0,
    )


def verify_answer(task: Any, answer: Any,
                  format: str = "word") -> WriteResult:
    """Verify a model's raw answer (text lines, a single string,
    or a Drawing) against a task. A form failure -- wrong shape,
    a token outside the task alphabet/colours -- gives 0 overall
    and 0 on both tests; per-rule diagnostics are still recorded
    on the best-effort reading. In unconstrained mode any valid
    symbol token is allowed (the task allows all symbols); in
    constrained mode only the task's allowed symbols are.

    ``format="word"`` (the default; existing calls are unchanged)
    parses the canonical ``colour=symbol`` text.
    ``format="symbol"`` parses the pure-symbol text (colour
    letter + symbol per cell, ``..`` empty, no commas) through
    ``engine.textgen.parse_symbol_answer``; its form issues zero
    verdict / result / TEST A / TEST B exactly like word-format
    form failures.

    Either way the result also carries the content/form
    diagnostics (``content_score`` and friends, ``form_score``,
    ``form_issue_count`` -- see the module docstring): cells
    correct after form normalisation, and the fraction of rows
    with no form issue. They are reported alongside the verdict
    and never change it: a content-perfect but form-flawed
    answer still scores verdict 0.0."""
    if format not in ("word", "symbol"):
        raise ValueError(
            f"unknown answer format {format!r} "
            f"(expected 'word' or 'symbol')")
    if isinstance(answer, Drawing):
        return verify_drawing(task, answer)
    width, height = task_size(task)
    colors = task_colors(task)
    if format == "symbol":
        # symbols=None in unconstrained mode, mirroring the word
        # format's alphabet=None (any valid symbol token allowed).
        symbols = None if task_symbol_mode(task) == "unconstrained" \
            else task_alphabet(task)
        drawing, issues, color_codes = _parse_symbol_answer(
            answer, width, height, colors, symbols)
        rows, n_answer_lines = _symbol_answer_rows(
            answer, width, color_codes)
        lines = _answer_lines(answer) or []
        row_clean = [
            _symbol_row_clean(line, width, colors, symbols,
                              color_codes)
            for line in lines
        ]
    else:
        alphabet = None if task_symbol_mode(task) == "unconstrained" \
            else task_alphabet(task)
        drawing, issues = parse_answer_text(
            answer, width, height, alphabet, colors)
        rows, n_answer_lines = _word_answer_rows(answer)
        lines = _answer_lines(answer) or []
        row_clean = [
            _word_row_clean(line, width, alphabet, colors)
            for line in lines
        ]
    result = verify_drawing(task, drawing)
    # Content/form diagnostics overwrite verify_drawing's
    # Drawing-input values with the raw-answer ones; verdict /
    # result / test_a / test_b semantics are untouched.
    (result.content_score, result.content_cells_matching,
     result.content_cells_total) = _content_diagnostics(
        rows, task_ideal_drawing(task), width, height)
    result.form_score = _form_score(
        height, n_answer_lines, row_clean, issues)
    result.form_issue_count = len(issues)
    if issues:
        result.form_issues = list(issues) + list(result.form_issues)
        result.result = 0.0
        # A form failure is not a correct solution, whatever the
        # best-effort reading satisfies: the verdict is 0.0 too.
        result.verdict = 0.0
        # A form failure zeroes the tests that exist on this task;
        # a partition with no rules stays absent, not 0.
        if result.test_a is not None:
            result.test_a = 0.0
        if result.test_b is not None:
            result.test_b = 0.0
    return result


# ---------------------------------------------------------------------------
# READ verification
# ---------------------------------------------------------------------------


def normalise_text(text: str) -> str:
    """Normalise a description text for comparison: strip each
    line, drop blank lines, collapse internal whitespace."""
    lines = []
    for line in str(text).splitlines():
        collapsed = " ".join(line.split())
        if collapsed:
            lines.append(collapsed)
    return "\n".join(lines)


def _line_issues(ideal_lines: List[str], model_lines: List[str]) -> List[str]:
    issues: List[str] = []
    n = max(len(ideal_lines), len(model_lines))
    for i in range(n):
        ideal_line = ideal_lines[i] if i < len(ideal_lines) else None
        model_line = model_lines[i] if i < len(model_lines) else None
        if ideal_line is None:
            issues.append(f"extra line {i}: {model_line!r}")
        elif model_line is None:
            issues.append(f"missing line {i}: {ideal_line!r}")
        elif ideal_line != model_line:
            issues.append(
                f"line {i} differs: expected {ideal_line!r}, "
                f"got {model_line!r}")
    return issues


def verify_read(task: Any, model_text: Any) -> ReadResult:
    """Verify a READ answer (drawing -> text) against the task's
    ideal text. Fully correct gives reference_length /
    model_length on NORMALISED lengths (whitespace alone never
    changes the result); any error gives 0, with the errors
    recorded per issue.

    "Fully correct" means either an exact match after
    normalisation, or a text that parses back through the
    canonical language into the same drawing and the same rules
    as the ideal -- so a correct rewording inside the canonical
    language scores by economy instead of 0. Free-prose
    rewordings outside the canonical language are not parsed.

    The TASK and SEED lines are NOT part of the answer: they
    are generator bookkeeping (the task's id and its generating
    seed) that no model can derive from the drawing, and they
    have nothing to do with reading or with general
    intelligence. Both the ideal and the model's text are
    stripped of those two lines before any comparison, so a
    fully correct derivable answer scores 1.0 with or without
    them, whatever their values. (Round 9 fix, Mohamed's
    decision: the lines were required but unchecked -- a
    correct answer without them scored 0.0 while wrong values
    scored 1.0.)
    """
    ideal = strip_task_seed_lines(task_ideal_text(task))
    ideal_norm = normalise_text(ideal)
    model_raw = model_text if isinstance(model_text, str) \
        else "\n".join(str(line) for line in (model_text or []))
    model_raw = strip_task_seed_lines(model_raw)
    model_norm = normalise_text(model_raw)
    reference_length = len(ideal_norm)
    model_length = len(model_norm)
    ideal_drawing = task_ideal_drawing(task)
    try:
        from .description import canonical_length as _canon_len
    except ImportError:
        from engine.description import canonical_length as _canon_len
    try:
        canon_len = _canon_len(ideal_drawing)
    except Exception:
        canon_len = reference_length

    def _economy() -> float:
        # Relative economy, reported separately from correctness:
        # canonical_length / model_length capped at 1.0. The
        # canonical text is the shortest the engine constructs,
        # NOT a proven absolute minimum.
        if model_length <= 0:
            return 0.0
        return min(1.0, canon_len / model_length)

    def _correct() -> ReadResult:
        return ReadResult(result=1.0, correct=True, issues=[],
                          reference_length=reference_length,
                          model_length=model_length,
                          economy=_economy(), canonical_length=canon_len)

    if model_norm == ideal_norm:
        return _correct()
    # Semantic acceptance: any taught-format description that
    # deterministically regenerates exactly the ideal drawing.
    try:
        from .description import regenerate_drawing
    except ImportError:
        from engine.description import regenerate_drawing
    try:
        if regenerate_drawing(model_raw) == ideal_drawing:
            return _correct()
    except Exception:
        pass
    # Old canonical language: same drawing suffices (rules need
    # not be restated; the drawing is what READ asks for).
    try:
        parsed = parse_description(model_raw)
        if parsed.ideal == ideal_drawing:
            return _correct()
    except Exception:
        pass
    issues = _line_issues(ideal_norm.split("\n"), model_norm.split("\n"))
    return ReadResult(result=0.0, correct=False, issues=issues,
                      reference_length=reference_length,
                      model_length=model_length,
                      economy=0.0, canonical_length=canon_len)
