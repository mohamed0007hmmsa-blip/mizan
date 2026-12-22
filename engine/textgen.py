"""Engine 2 -- text generation.

Generates the texts that describe a drawing precisely AND state
the general concise rules that make the shape. Three texts per
task, all derived from the same task, so they cannot disagree:

* ``describe(task)`` -- the CANONICAL text. One line per fact,
  in a fixed order, with runs of equal blocks merged
  (``x0-x1 color symbol``), one line per rule with its
  parameters sorted, and a ``UNIQUE yes|no`` line recording the
  engine's uniqueness verdict for the rule set. This is the text
  the round-trip runs on: ``parse_description(describe(task))``
  must give back the same task, and ``describe`` of the parsed
  task must give back the same text. A text one side cannot
  represent is refused loudly (``ValueError``), never silently
  changed.
* ``prompt(task)`` -- the full-precision human-readable text
  sent to a model for the WRITE task: the grid, the shape
  family, the alphabets, and the general rules in sentences.
  It NEVER states the ideal drawing's cells: the ideal drawing
  is held by the engine and is never shown to the model. The
  prompt is derived text, not a second source of truth; the
  round-trip is defined on the canonical description. For a
  task issued as UNIQUE it states that exactly one drawing
  satisfies all the rules.
* ``read_prompt(task)`` -- the text sent to a model for the
  READ task (drawing -> text): the drawing's rows, the
  instruction to answer in the canonical format, and a worked
  EXAMPLE of that format on a fixed tiny task (clearly marked
  as an example, with different content from the task itself).
  The old READ failure (Mercury READ 101 scored 0.0 on a task
  whose prompt showed no example of the canonical format) is
  fixed here: the format is always shown. The example is a
  fixed 2x2 task; it never contains a cell of the task's own
  ideal drawing.

Symbol format (Mohamed's correction: symbols and patterns, not
words): ``prompt_symbol(task)`` is a measurement-surface variant
of the WRITE prompt in which each cell is two characters -- a
colour letter plus a symbol (``R-``, ``B+``), ``..`` for empty --
with a colour-letter legend and the rule sentences' colour words
replaced by their codes. ``format_drawing_symbol`` renders a
drawing in that format and ``parse_symbol_answer`` parses a
model's symbol-format answer back, totally (never raising), with
form issues recorded. The symbol format is a variant surface
only: the word format above (``prompt`` / ``describe`` /
``read_prompt``) is unchanged, byte for byte. TASK and SEED are
generator bookkeeping and never appear in any prompt
(``prompt``, ``prompt_symbol``, or ``read_prompt``).

Minimality, stated in scope: the canonical text is minimal
within its own defined language -- no line can be deleted and
no run split without changing the task, because the parser
requires every line and every run is maximal. Minimality
outside that defined language (a shorter description in some
other language) is not claimed here; that is an open item for
the proof work, not a property of this code.

Soundness: every sentence the canonical text states is true
of the task's ideal drawing and rules, because the text is
written from the drawing and the rules themselves, and the
parser rebuilds exactly that drawing and those rules.

This module is pure and deterministic: no I/O, no randomness,
no model calls, no fabricated data.
"""

from __future__ import annotations

import re
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .blocks import COLORS, Block, Drawing, is_valid_token
from .program import (
    RULE_KINDS, SHAPE_KINDS, Rule, Task, rule_param_order, rule_params,
    rule_sort_key,
)

__all__ = [
    "describe",
    "strip_task_seed_lines",
    "prompt",
    "COLOR_CODES",
    "format_drawing_symbol",
    "parse_symbol_answer",
    "prompt_symbol",
    "read_prompt",
    "READ_FORMAT_EXAMPLE",
    "parse_description",
    "generate_from_description",
    "check_round_trip",
    "round_trip_check",
    "describe_rule",
    "parse_rule_line",
]

#: A worked example of the canonical description format, shown in
#: every READ prompt. It is a fixed tiny task (2x2, a red row),
#: clearly NOT the task being read. It carries NO task id and NO
#: seed: those two lines are generator bookkeeping, not part of
#: what a READ answer must contain (a model cannot derive them
#: from the drawing), so the example does not teach them.
#: The example is parseable by ``parse_description`` (the tests
#: check that). It teaches the format only; it never states a
#: cell of the task's own drawing.
READ_FORMAT_EXAMPLE = (
    "SIZE 2 2\n"
    "SHAPE line\n"
    "MODE constrained\n"
    "SYMBOLS *,#\n"
    "COLORS red,blue\n"
    "ROW 0: 0-1 red *\n"
    "RULE count target=color value=red n=2 op==\n"
    "UNIQUE no\n"
    "END"
)


# ---------------------------------------------------------------------------
# Canonical description: describe(task) -> text
# ---------------------------------------------------------------------------

def _range_text(a: int, b: int) -> str:
    """Minimal range text: a single cell is just its number,
    a run is ``a-b``. No redundant token is ever emitted."""
    return f"{a}" if a == b else f"{a}-{b}"


def _row_runs(drawing: Drawing, y: int) -> List[Tuple[int, int, Block]]:
    """Maximal runs of consecutive filled cells in row ``y``
    that share colour and symbol, as ``(x0, x1, block)``."""
    runs: List[Tuple[int, int, Block]] = []
    x = 0
    while x < drawing.width:
        block = drawing.at(x, y)
        if block is None:
            x += 1
            continue
        x0 = x
        while (x + 1 < drawing.width
               and drawing.at(x + 1, y) is not None
               and (drawing.at(x + 1, y).color, drawing.at(x + 1, y).symbol)
               == (block.color, block.symbol)):
            x += 1
        runs.append((x0, x, block))
        x += 1
    return runs


def _rule_line(rule: Rule) -> str:
    """The canonical spelling of a rule: ``RULE <kind>`` followed
    by its parameters in the kind's declaration order (see
    ``program.rule_param_order``). Storage is sorted; spelling
    follows declaration order, so the text reads naturally."""
    order = rule_param_order(rule.kind)
    by_key = dict(rule.params)
    params = " ".join(f"{k}={by_key[k]}" for k in order)
    return f"RULE {rule.kind} {params}".rstrip()


def describe_rule(rule: Rule) -> str:
    """The canonical one-line text stating ``rule`` exactly, in
    the unified rule vocabulary. This is the single spelling of a
    rule in text; the inference family and the verifier use it."""
    return _rule_line(rule)


def parse_rule_line(line: str) -> Rule:
    """Parse one canonical ``RULE ...`` line back into a Rule.
    Raises ValueError on a malformed line, an unknown kind, or a
    non-canonical spelling (re-serialising must reproduce the
    line exactly)."""
    m = re.fullmatch(r"RULE (\S+)(?: (.*))?", line.strip())
    if m is None:
        raise ValueError(f"bad RULE line: {line!r}")
    kind = m.group(1)
    if kind not in RULE_KINDS:
        raise ValueError(f"unknown rule kind {kind!r}")
    params = dict(_PARAM_RE.findall(m.group(2) or ""))
    rule = Rule(kind, rule_params(kind, **params))
    if _rule_line(rule) != line.strip():
        raise ValueError(f"RULE line is not canonical: {line!r}")
    return rule


def describe(task: Task) -> str:
    """The canonical minimal text for ``task``.

    Fixed line order, one line per fact, maximal runs, one
    line per rule, sorted rule lines, then the ``UNIQUE`` line
    recording the engine's uniqueness verdict. Deterministic:
    the same task always gives the same text.

    The first two lines are GENERATOR BOOKKEEPING, not content:
    ``TASK`` is the task's id (for logging and deduplication)
    and ``SEED`` is the random seed that generated it (for
    reproducibility). Neither can be derived from the drawing,
    and neither has anything to do with reading or with general
    intelligence. They are part of the task RECORD (so the text
    round-trips back into the same task), but they are NOT part
    of the READ answer: ``verify_read`` strips them from both
    the ideal and the model's text before scoring, and
    ``READ_FORMAT_EXAMPLE`` does not show them. A READ answer
    that states everything derivable from the drawing scores
    1.0 with or without these two lines, whatever their values.
    """
    lines = [
        f"TASK {task.task_id}",
        f"SEED {task.seed}",
        f"SIZE {task.width} {task.height}",
        f"SHAPE {task.shape_kind}",
        f"MODE {task.symbol_mode}",
        f"SYMBOLS {','.join(task.allowed_symbols)}",
        f"COLORS {','.join(task.allowed_colors)}",
    ]
    for y in range(task.height):
        runs = _row_runs(task.ideal, y)
        if not runs:
            continue
        parts = " | ".join(
            f"{_range_text(x0, x1)} {block.color} {block.symbol}"
            for (x0, x1, block) in runs)
        lines.append(f"ROW {y}: {parts}")
    for rule in sorted(task.rules, key=rule_sort_key):
        lines.append(_rule_line(rule))
    lines.append(f"UNIQUE {'yes' if task.unique else 'no'}")
    lines.append("END")
    return "\n".join(lines) + "\n"


def strip_task_seed_lines(text: str) -> str:
    """Remove the TASK and SEED bookkeeping lines from a
    canonical description.

    Those two lines state how the task was made (its id and
    its generating seed); they cannot be derived from the
    drawing and they are not part of what a READ answer must
    contain. ``verify_read`` applies this to both the ideal
    and the model's text, so the two lines are invisible to
    READ scoring: present or absent, right or wrong, they
    change nothing. Other lines are returned unchanged.
    """
    if not isinstance(text, str):
        return text
    kept = [ln for ln in text.splitlines()
            if not ln.strip().startswith(("TASK ", "SEED "))]
    return "\n".join(kept) + ("\n" if kept else "")


# ---------------------------------------------------------------------------
# Full-precision prompt: prompt(task) -> text for a model (WRITE)
# ---------------------------------------------------------------------------

def _rule_sentence(rule: Rule) -> str:
    kind = rule.kind
    if kind == "count":
        return (f"Exactly {rule.get('n')} blocks hold {rule.get('target')} "
                f"{rule.get('value')}" if rule.get("op") == "==" else
                f"{'At least' if rule.get('op') == '>=' else 'At most'} "
                f"{rule.get('n')} blocks hold {rule.get('target')} {rule.get('value')}")
    if kind == "percentage":
        op = {">=": "at least"}.get(rule.get("op"), "at most" if rule.get("op") == "<=" else "exactly")
        return (f"The number of blocks holding {rule.get('target')} {rule.get('value')} is {op} {rule.get('p')} percent of all filled blocks, rounded half up to a whole number of blocks")
    if kind == "mixed":
        return (f"Exactly {rule.get('n1')} blocks hold {rule.get('target')} {rule.get('value1')}, and among the remaining blocks the number holding {rule.get('target')} {rule.get('value2')} is exactly {rule.get('p2')} percent of the remaining blocks, rounded half up to a whole number of blocks")
    if kind == "equal_division":
        return (f"The filled blocks are divided equally among {rule.get('target')} {rule.get('values')}, {rule.get('each')} each")
    if kind in ("adjacency_ban", "adjacency_require"):
        verb = "must not have" if kind == "adjacency_ban" else "must have"
        location = {
            ("2", "left"): "in the same row, one or two cells to the left",
            ("2", "right"): "in the same row, one or two cells to the right",
            ("2", "any"): "in the same row, one or two cells away on either side",
            ("1", "left"): "in the immediately neighbouring cell to the left",
            ("1", "right"): "in the immediately neighbouring cell to the right",
        }.get((rule.get("radius"), rule.get("direction")), "in one of the four side-sharing neighbouring cells")
        return f"A block of {rule.get('first')} {verb} a block of {rule.get('second')} {location}"
    if kind == "position":
        return (f"The block at x={rule.get('x')}, y={rule.get('y')} must be {rule.get('color')} {rule.get('symbol')}")
    if kind == "symmetry":
        if rule.get("axis") == "both":
            return "The drawing is symmetric across both the vertical and horizontal axes"
        return f"The drawing is symmetric across the {rule.get('axis')} axis"
    if kind == "tiling":
        return (f"For every filled cell, any filled cell shifted right by {rule.get('period_x')} block(s), shifted down by {rule.get('period_y')} block(s), or shifted by both amounts together holds the same colour and symbol; empty cells are not constrained by this rule")
    if kind == "exclusion":
        return (f"The rectangle from x={rule.get('x0')}, y={rule.get('y0')} to x={rule.get('x1')}, y={rule.get('y1')} is empty")
    if kind == "construction":
        return (f"Every cell of the {rule.get('shape')} with apex at x={rule.get('apex_x')}, y={rule.get('apex_y')} and {rule.get('rows')} rows (row widths 1, 3, 5 and so on downward) is filled; this rule alone does not forbid filled cells elsewhere")
    raise ValueError(f"unknown rule kind {kind!r}")


def answer_format_sentence(width: int, height: int) -> str:
    """Exact word-format answer sentence (mirrors Rust).

    Prompt-only wording: seeds, rules and ideals are unchanged;
    prompt-level comparisons across this boundary are not the
    same ruler wording.
    """
    return (
        f"ANSWER FORM (exact): answer with ONLY the drawing: {height} lines "
        f"in top-to-bottom order, each line {width} cells separated by "
        "commas with no spaces; each cell is colour=symbol, or . for an "
        "empty cell. No explanation, no other text, no code fence. "
        "Requested exact form: no blank lines, no leading or trailing "
        "spaces, no trailing newline. (Declared scoring equivalence: "
        "blank lines or leading/trailing whitespace alone never change "
        f"correctness — form defect only.) Skeleton: one line of {width} "
        f"comma-separated cells, repeated {height} times.")


def _prompt_spec(task: Task) -> str:
    """Specification sentences without the answer-format sentence.

    The symbol-format prompt states its own two-character form
    in its head, so its body is this specification only.

    States the task and the general rules ONLY: grid size, shape
    family, the alphabets that may be used, and every general
    rule in sentences. It NEVER states the ideal drawing's cells:
    no row, no run, no cell position of the ideal drawing appears
    here. The ideal drawing is held by the engine and is never
    shown to the model; a model that copies this prompt verbatim
    scores 0, because the prompt is prose, not a drawing, and it
    contains no cell of the answer. For a task issued as UNIQUE
    it states that exactly one drawing satisfies all the rules.
    """
    sentences = [
        f"Draw on a {task.width} by {task.height} grid of blocks, "
        f"x from 0 to {task.width - 1} left to right, "
        f"y from 0 to {task.height - 1} top to bottom.",
        f"The base shape family is {task.shape_kind.replace('_', ' ')}; that label is not an extra rule, and the general rules below are the complete specification, including any empty cells or deviations they require.",
    ]
    if task.symbol_mode == "constrained":
        sentences.append(
            f"Use only these symbols: {', '.join(task.allowed_symbols)}. "
            f"Use only these colours: {', '.join(task.allowed_colors)}.")
    else:
        sentences.append(
            "Any symbol may be used. "
            f"Use only these colours: {', '.join(task.allowed_colors)}.")
    sentences.append("General rules: " + " ".join(
        _rule_sentence(r) + "." for r in task.rules))
    if task.unique:
        sentences.append(
            "There is exactly one drawing that satisfies all the rules.")
    return " ".join(sentences)


def prompt(task: Task) -> str:
    """Full-precision WRITE prompt: specification plus the exact
    answer format the scorer accepts. Never states the ideal's
    cells, TASK, or SEED."""
    return (_prompt_spec(task) + " "
            + answer_format_sentence(task.width, task.height))


# ---------------------------------------------------------------------------
# Symbol format: symbols and patterns, not words (measurement variant)
# ---------------------------------------------------------------------------

#: Colour name -> single-letter code for the symbol format. Covers
#: every colour in ``engine.blocks.COLORS`` (the tests check the
#: two stay in step). Black is X (B is blue); white is W.
COLOR_CODES: Dict[str, str] = {
    "red": "R",
    "blue": "B",
    "green": "G",
    "yellow": "Y",
    "orange": "O",
    "purple": "P",
    "black": "X",
    "white": "W",
}

#: Reverse of COLOR_CODES: colour letter -> colour name.
_CODE_COLORS: Dict[str, str] = {code: color for color, code in COLOR_CODES.items()}

#: Word-boundary matcher for colour words in prompt prose. The
#: boundary is what makes every phrasing replace cleanly: the
#: alphabet list ("colours: red, blue"), rule sentences ("color
#: red", "must be red -"), adjacency tokens ("color:red"), and
#: comma-joined value lists ("color green,yellow") all carry the
#: colour as a whole word, while a colour name inside a longer
#: word is never touched.
_COLOR_WORD_RE = re.compile(
    r"\b(" + "|".join(sorted(COLOR_CODES, key=len, reverse=True)) + r")\b")


def format_drawing_symbol(drawing: Drawing) -> Tuple[str, ...]:
    """Render ``drawing`` in the symbol format: one string per
    row, each exactly ``2 * width`` characters, each cell two
    characters -- the colour letter (see ``COLOR_CODES``) plus
    the symbol, e.g. ``R-`` or ``B+`` -- and ``..`` for an empty
    cell. No commas, no spaces, no words.

    Raises ValueError if a filled cell cannot be written in this
    format (a colour with no code, or a symbol that is not a
    single character): silently widening a row would break the
    fixed-width contract the format exists to state.
    """
    rows: List[str] = []
    for y in range(drawing.height):
        parts: List[str] = []
        for x in range(drawing.width):
            block = drawing.at(x, y)
            if block is None:
                parts.append("..")
                continue
            code = COLOR_CODES.get(block.color)
            if code is None:
                raise ValueError(
                    f"colour {block.color!r} has no symbol-format code")
            if len(block.symbol) != 1:
                raise ValueError(
                    f"symbol {block.symbol!r} is not a single character, "
                    f"so it cannot be written in the symbol format")
            parts.append(code + block.symbol)
        rows.append("".join(parts))
    return tuple(rows)


def parse_symbol_answer(answer: Any, width: int, height: int,
                        colors: Optional[Sequence[str]],
                        symbols: Optional[Sequence[str]]
                        ) -> Tuple[Drawing, List[str]]:
    """Parse a model's symbol-format answer into a Drawing.

    Total: never raises. Malformed input yields a best-effort
    Drawing of the requested size plus a list of form issues:
    wrong line count, wrong line length, an unknown colour
    letter (or a colour outside the task colours), and a symbol
    outside the task alphabet. A cell with a form issue is left
    empty in the best-effort drawing; the issue list is what
    marks the answer's form as wrong.

    ``answer`` may be one string (one row per line) or a
    list/tuple of line strings. Line length is measured as
    written: a trailing sentence period making a line
    ``2 * width + 1`` characters is recorded as a form issue,
    and the first ``2 * width`` characters are still parsed
    best-effort (likewise any over-long line); a short line is
    parsed as far as its complete cells reach. Lines beyond
    ``height`` are counted in the line-count issue and not
    parsed; missing lines leave their rows empty.

    ``colors`` is the task's allowed colour names; a colour
    letter naming a colour outside them is a form issue.
    ``colors=None`` allows every engine colour. ``symbols`` is
    the task's allowed symbol alphabet; ``symbols=None`` allows
    any single valid symbol character (unconstrained mode),
    mirroring ``engine.verify.parse_answer_text``.
    """
    issues: List[str] = []

    def _dimension(value: Any, name: str) -> int:
        if isinstance(value, bool):
            issues.append(f"{name} {value!r} is not a positive integer")
            return 1
        try:
            number = int(value)
        except (TypeError, ValueError):
            issues.append(f"{name} {value!r} is not a positive integer")
            return 1
        if number <= 0:
            issues.append(f"{name} {value!r} is not a positive integer")
            return 1
        return number

    width = _dimension(width, "width")
    height = _dimension(height, "height")

    if colors is None:
        colors_set = set(COLORS)
    elif isinstance(colors, str):
        colors_set = {part.strip() for part in colors.split(",") if part.strip()}
    else:
        try:
            colors_set = set(colors)
        except TypeError:
            issues.append(f"colours {colors!r} are not a sequence of colour names")
            colors_set = set(COLORS)

    symbols_set: Optional[set]
    if symbols is None:
        symbols_set = None
    elif isinstance(symbols, str):
        symbols_set = set(symbols)
    else:
        try:
            symbols_set = set(symbols)
        except TypeError:
            issues.append(f"symbols {symbols!r} are not a sequence of symbols")
            symbols_set = None

    if isinstance(answer, str):
        raw_lines: List[Any] = answer.splitlines()
    elif isinstance(answer, (list, tuple)):
        raw_lines = list(answer)
    else:
        return Drawing.empty(width, height), ["answer is not text"]

    if len(raw_lines) != height:
        issues.append(
            f"answer has {len(raw_lines)} lines, expected {height}")

    expected_length = 2 * width
    grid: List[List[Optional[Block]]] = [
        [None for _ in range(width)] for _ in range(height)]
    for y in range(height):
        line = raw_lines[y] if y < len(raw_lines) else ""
        if not isinstance(line, str):
            issues.append(f"line {y} is not text")
            continue
        if len(line) != expected_length:
            if len(line) == expected_length + 1 and line.endswith("."):
                issues.append(
                    f"line {y} has {len(line)} characters, expected "
                    f"{expected_length} (trailing period)")
            else:
                issues.append(
                    f"line {y} has {len(line)} characters, expected "
                    f"{expected_length}")
        # Best effort: parse the complete cells the line carries,
        # up to the grid width; an over-long line's extra
        # characters (a trailing period included) are not cells.
        for x in range(min(width, len(line) // 2)):
            pair = line[2 * x:2 * x + 2]
            if pair == "..":
                continue
            color = _CODE_COLORS.get(pair[0])
            if color is None:
                issues.append(
                    f"line {y} cell {x}: unknown colour letter {pair[0]!r}")
                continue
            if color not in colors_set:
                issues.append(
                    f"line {y} cell {x}: colour letter {pair[0]!r} "
                    f"({color}) is not in the task colours")
                continue
            symbol = pair[1]
            if symbols_set is not None:
                if symbol not in symbols_set:
                    issues.append(
                        f"line {y} cell {x}: symbol {symbol!r} is not in "
                        f"the task alphabet")
                    continue
            elif symbol == "." or not is_valid_token(symbol):
                issues.append(
                    f"line {y} cell {x}: symbol {symbol!r} is not a "
                    f"valid symbol token")
                continue
            grid[y][x] = Block(x=x, y=y, color=color, symbol=symbol)
    drawing = Drawing(
        width=width, height=height,
        cells=tuple(tuple(row) for row in grid))
    return drawing, issues


def prompt_symbol(task: Task) -> str:
    """The full-precision WRITE prompt in the symbol format.

    An instruction head (answer with ONLY the drawing: ``height``
    lines, each exactly ``2 * width`` characters, each cell a
    colour letter plus a symbol, ``..`` for empty, no commas, no
    spaces, no explanation, and the colour-letter legend for the
    task's colours) followed by the task body: the prompt specification
    with every colour word replaced by its code, word-boundary
    matched, so the alphabet list, the rule sentences, position
    sentences, and adjacency tokens ("color:red") all speak in
    codes. The word-format ``prompt`` itself is untouched.

    Like ``prompt``, this NEVER states the ideal drawing's cells:
    no symbol-format ideal row and no canonical (``colour=symbol``)
    ideal row appears here, and neither do TASK or SEED. For a
    task issued as UNIQUE the body's unique sentence is inherited
    unchanged: exactly one drawing satisfies all the rules.
    """
    legend_colors: List[str] = []
    for color in task.allowed_colors:
        if color in COLOR_CODES and color not in legend_colors:
            legend_colors.append(color)
    legend = ", ".join(f"{COLOR_CODES[color]}={color}"
                       for color in legend_colors)
    head = (
        "You are solving a drawing task. No internet, no tools, no search. "
        "Think as long as you need, then answer with ONLY the drawing: "
        f"{task.height} lines, each line exactly {2 * task.width} "
        "characters. Each cell is two characters: a colour letter "
        "followed by a symbol, for example R- or B+. "
        f"Colour letters: {legend}. "
        "An empty cell is .. (two dots). No commas, no spaces, no "
        "explanation, just the drawing. "
        "Requested exact form: no blank lines, no leading or trailing "
        "spaces, no trailing newline. (Declared scoring equivalence: "
        "blank lines or leading/trailing whitespace alone never change "
        "correctness — form defect only.)"
    )
    body = _COLOR_WORD_RE.sub(
        lambda match: COLOR_CODES[match.group(1)], _prompt_spec(task))
    return head + "\n\n" + body


# ---------------------------------------------------------------------------
# READ prompt: read_prompt(task) -> text for a model (drawing -> text)
# ---------------------------------------------------------------------------

def read_prompt(task: Task) -> str:
    """The text sent to a model for the READ task.

    Shows the drawing's rows (that is the task: describe this
    drawing), instructs the model to answer in the canonical
    format, and SHOWS that format with the fixed worked example
    ``READ_FORMAT_EXAMPLE`` -- a different tiny task, clearly
    marked as an example. A READ prompt without a format example
    is invalid (the Mercury READ 101 failure); this prompt always
    carries one. The example never contains a cell of the task's
    own ideal drawing. Semantic equivalence is also accepted at
    verification time (see ``engine.verify.verify_read``): a text
    that parses back to the same drawing and rules scores by
    economy even if it is not a byte-identical copy of the ideal
    text.
    """
    from .description import READ_FORMAT_RULES, READ_TAUGHT_EXAMPLE
    rows = task.ideal.rows_as_text()
    lines = [
        "You are solving a reading task. No internet, no tools, no search.",
        "Below is a drawing as rows of colour=symbol cells "
        "(. means empty). First, the relative description format "
        "is taught explicitly; then find the SHORTEST description "
        "in this format that the engine understands and that "
        "regenerates exactly this drawing. A shorter correct "
        "description scores higher economy, reported separately "
        "from correctness. Any description in this format that "
        "regenerates the drawing exactly is correct.",
        "",
        READ_FORMAT_RULES,
        "",
        READ_TAUGHT_EXAMPLE,
        "",
        "Now describe THIS drawing:",
        "",
    ]
    lines.extend(rows)
    lines.append("")
    lines.append("No explanation, no extra text, just the description.")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Parsing: parse_description(text) -> Task (strict, exact inverse)
# ---------------------------------------------------------------------------

_RUN_RE = re.compile(r"(\d+)(?:-(\d+))? (\S+) (\S+)")
_PARAM_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)=(\S+)")


def parse_description(text: str) -> Task:
    """Parse a canonical description back into a task.

    Strict: any line that is not in the canonical language, any
    unknown shape or rule kind, any out-of-range coordinate, any
    duplicate or missing required line raises ValueError. The
    parsed task's canonical description equals the input text
    exactly when the input was canonical. The ``UNIQUE`` line is
    optional (texts written before it default to ``no``); when
    present it must be ``yes`` or ``no``.

    The ``TASK`` and ``SEED`` lines are OPTIONAL bookkeeping:
    a text without them parses fine, with task id ``UNKNOWN``
    and seed 0. They state how the task was made, not what the
    drawing is, and a READ answer is never required to carry
    them (see ``strip_task_seed_lines``). When present they are
    validated (non-empty id, non-negative integer seed) but
    their values are carried through, never checked against
    any other task.
    """
    if not isinstance(text, str) or not text.strip():
        raise ValueError("description must be a non-empty string")
    lines = [ln.strip() for ln in text.strip().splitlines() if ln.strip()]
    if not lines or lines[-1] != "END":
        raise ValueError("description must end with an END line")
    lines = lines[:-1]

    fields: Dict[str, str] = {}
    rows: Dict[int, List[Tuple[int, int, str, str]]] = {}
    rule_lines: List[str] = []
    unique = False
    seen_unique = False
    seen_headers = set()
    for ln in lines:
        if ln.startswith("ROW "):
            m = re.fullmatch(r"ROW (\d+): (.+)", ln)
            if m is None:
                raise ValueError(f"bad ROW line: {ln!r}")
            y = int(m.group(1))
            if y in rows:
                raise ValueError(f"duplicate ROW line for y={y}")
            runs = []
            for part in m.group(2).split(" | "):
                rm = re.fullmatch(_RUN_RE, part.strip())
                if rm is None:
                    raise ValueError(f"bad run in ROW line: {part!r}")
                x0 = int(rm.group(1))
                x1 = int(rm.group(2)) if rm.group(2) is not None else x0
                if x1 < x0:
                    raise ValueError(f"bad run range in ROW line: {part!r}")
                runs.append((x0, x1, rm.group(3), rm.group(4)))
            rows[y] = runs
        elif ln.startswith("RULE "):
            rule_lines.append(ln)
        elif ln.startswith("UNIQUE "):
            if seen_unique:
                raise ValueError("duplicate UNIQUE line")
            seen_unique = True
            value = ln[len("UNIQUE "):].strip()
            if value == "yes":
                unique = True
            elif value == "no":
                unique = False
            else:
                raise ValueError(f"bad UNIQUE value: {value!r}")
        else:
            key, _, value = ln.partition(" ")
            if key in seen_headers:
                raise ValueError(f"duplicate header line: {key}")
            if key not in ("TASK", "SEED", "SIZE", "SHAPE", "MODE",
                           "SYMBOLS", "COLORS"):
                raise ValueError(f"unknown header line: {ln!r}")
            seen_headers.add(key)
            fields[key] = value

    for key in ("SIZE", "SHAPE", "MODE", "SYMBOLS", "COLORS"):
        if key not in fields:
            raise ValueError(f"description is missing the {key} line")
    # TASK and SEED are optional bookkeeping (see docstring):
    # absent means "not stated", never an error.
    task_id = fields.get("TASK", "UNKNOWN")
    if not task_id or any(ch.isspace() for ch in task_id):
        raise ValueError(f"bad task id {task_id!r}")
    if "SEED" in fields:
        try:
            seed = int(fields["SEED"])
        except ValueError:
            raise ValueError(f"bad SEED value {fields['SEED']!r}") from None
        if seed < 0:
            raise ValueError(f"seed must be non-negative, got {seed}")
    else:
        seed = 0
    size_parts = fields["SIZE"].split()
    if len(size_parts) != 2:
        raise ValueError(f"bad SIZE line: {fields['SIZE']!r}")
    width, height = int(size_parts[0]), int(size_parts[1])
    if width <= 0 or height <= 0:
        raise ValueError(f"grid size must be positive, got {width}x{height}")
    shape_kind = fields["SHAPE"]
    if shape_kind not in SHAPE_KINDS:
        raise ValueError(f"unknown shape kind {shape_kind!r}")
    mode = fields["MODE"]
    if mode not in ("constrained", "unconstrained"):
        raise ValueError(f"unknown symbol mode {mode!r}")
    symbols = tuple(fields["SYMBOLS"].split(",")) if fields["SYMBOLS"] else ()
    colors = tuple(fields["COLORS"].split(",")) if fields["COLORS"] else ()

    blocks: List[Block] = []
    for y, runs in rows.items():
        if not (0 <= y < height):
            raise ValueError(f"ROW y={y} is outside the grid")
        for (x0, x1, color, symbol) in runs:
            if not (0 <= x0 < width and 0 <= x1 < width):
                raise ValueError(f"run x={x0}-{x1} is outside the grid")
            for x in range(x0, x1 + 1):
                blocks.append(Block(x=x, y=y, color=color, symbol=symbol))
    drawing = Drawing.from_cells(width, height, blocks)
    if drawing.n_filled < 1:
        raise ValueError("a description must describe at least one filled block")

    rules: List[Rule] = []
    for ln in rule_lines:
        rules.append(parse_rule_line(ln))
    rules.sort(key=rule_sort_key)

    task = Task(
        task_id=task_id,
        seed=seed,
        width=width,
        height=height,
        shape_kind=shape_kind,
        symbol_mode=mode,
        allowed_symbols=symbols,
        allowed_colors=colors,
        rules=tuple(rules),
        ideal=drawing,
        unique=unique,
    )
    task.description = describe(task)
    task.prompt = prompt(task)
    return task


def generate_from_description(text: str) -> Task:
    """Rebuild a task from its canonical description. This is
    the ``generate(describe(d))`` direction of the round-trip:
    the rebuilt task's ideal drawing is the drawing the
    description describes."""
    return parse_description(text)


# ---------------------------------------------------------------------------
# Round-trip self-check.
# ---------------------------------------------------------------------------

def check_round_trip(tasks: Sequence[Task]) -> Dict[str, object]:
    """Check the round-trip identities on each task:

    * ``parse_description(describe(t)) == t`` (task identity),
    * ``describe(parse_description(describe(t))) == describe(t)``
      (text identity).

    Returns ``{"checked": n, "mismatches": m, "details": [...]}``
    where ``details`` lists the task id and the failing identity
    for every mismatch. Any mismatch is a bug, not a tolerance.
    """
    details: List[str] = []
    for task in tasks:
        text = describe(task)
        try:
            back = parse_description(text)
        except ValueError as exc:
            details.append(f"{task.task_id}: parse failed: {exc}")
            continue
        if back != task:
            details.append(f"{task.task_id}: parsed task differs from generated task")
        if describe(back) != text:
            details.append(f"{task.task_id}: re-described text differs from original text")
        # The other direction: generating from the description
        # gives a task whose description is the same text.
        if generate_from_description(text).description != text:
            details.append(f"{task.task_id}: generate(describe) text differs")
    return {"checked": len(tasks), "mismatches": len(details), "details": details}


def round_trip_check(tasks: Sequence[Task]) -> Dict[str, object]:
    """Alias for :func:`check_round_trip`."""
    return check_round_trip(tasks)


if __name__ == "__main__":
    from .drawing import generate_tasks

    print(check_round_trip(generate_tasks(50)))
