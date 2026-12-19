"""Engine 1 -- drawing generation.

Generates drawings from blocks, and the task that goes with
each drawing. Generation is constructive, in this order:

1. Pick a shape family and a size (both are parameters, never
   a fixed list): the shape cells are chosen first.
2. Fill the shape cells with colours and symbols.
3. Derive the rules FROM the finished drawing, so every rule
   holds on the ideal drawing by construction. A rule that does
   not hold is never issued; generation retries (or fails
   loudly) instead of issuing an unsatisfiable task.
   Feasibility is therefore a property of how the task was
   built, not a claim checked afterwards -- and it is ALSO
   checked afterwards: every issued task passes
   :func:`engine.rules.validate_rule_set` with its own drawing
   as witness, and every full task passes
   :func:`engine.verify.validate_task_complete` before it is
   issued. The gates are called by the generator, not just
   documented.
4. The task carries its ideal drawing with it: task + ideal
   solution are generated together, every time.
5. ENGINEERED UNIQUENESS (``engine/uniqueness.py``): the
   GENERATE -> CHECK -> ADD RULE loop. The rule set is checked
   for uniqueness by exhaustive enumeration where feasible; if
   a second solution exists, a discriminating rule admitting
   the ideal and excluding the other solution is added, and the
   check repeats. A task is issued as UNIQUE only when the
   check proves exactly one solution; otherwise it is issued
   as NON-UNIQUE with the reason recorded -- never issued as
   unique. Uniqueness comes from interacting global rules:
   per-cell ``position`` rules are only ever added when no
   global rule discriminates the pair, and they stay a minority
   of the rule set.
6. MINIMUM TASK STRENGTH: no degenerate tasks. Every issued
   task has at least ``MIN_RULES`` rules, at least
   ``MIN_FILLED_CELLS`` filled cells, and no one-cell neighbour
   of the ideal scores 1.0 (the measured difficulty floor in
   ``engine/uniqueness.py``). An attempt that cannot meet the
   floor fails and is retried -- never issued weak.

No silent substitution: when the caller requests a shape family,
rule kinds or a rule count, the issued task honours exactly
that request -- same family, exactly that many rules, kinds
drawn from the requested list with every requested kind
present. A request that cannot be built within the attempt
budget raises RuntimeError (a generation failure), never a
different task issued silently. The task id reflects the
issued rules and the uniqueness verdict, so a substituted task
could not hide behind the requested task's id.

Sizes are arbitrary positive integers, given as parameters
(``width`` / ``height``). Irregular shapes are a first-class
family (``irregular``): a random connected blob, whose size is
a parameter too. Fresh random tasks come from the seed: pass
``seed=None`` for a fresh random seed on every run (the
default), or an explicit seed to reproduce the same task.

The text for a task (canonical description and full-precision
prompt) is the text engine's job: see ``engine/textgen.py``.
``generate_task`` fills those fields in through the text engine
and runs the never-asks-without-ideal gate before issuing the
task; ``generate_full_task`` is kept as an alias.

This module is pure except for the fresh-seed default: no I/O,
no model calls, no fabricated data.
"""

from __future__ import annotations

import random
import secrets
import time
from typing import Dict, List, Optional, Sequence, Tuple

from .blocks import COLORS, LETTERS, SYMBOLS, Block, Drawing
from .program import RULE_KINDS, SHAPE_KINDS, Rule, Task, rule_params, rule_sort_key
from .propagate import prove_unique
from .rules import _pyramid_cells, check_rule, validate_rule_set
from .uniqueness import (
    DEFAULT_NODE_BUDGET,
    DEFAULT_TIME_BUDGET_S,
    MAX_DISCRIMINATORS,
    MIN_FILLED_CELLS,
    MIN_RULES,
    check_uniqueness,
    check_uniqueness_expanded,
    difficulty_floor_ok,
    enforce_uniqueness,
    enforce_uniqueness_expanded,
    fresh_novel_symbol,
    rule_mentions_symbol,
    find_discriminator,
    find_discriminators,
    position_add_allowed,
)

__all__ = [
    "generate_task",
    "generate_full_task",
    "generate_tasks",
    "generate_propagation_task",
    "generate_from_description",
    "round_trip_self_check",
    "fresh_seed",
]

#: How many fills are tried per generation attempt before the
#: attempt is abandoned (and retried from fresh shape cells).
_MAX_FILL_ATTEMPTS = 20

#: How many whole generation attempts are tried before a request
#: is declared unbuildable (a generation failure, never a task
#: without a solution or a silently different task).
_MAX_ATTEMPTS = 100

#: Colour/symbol palettes are defaults only; callers may pass
#: their own alphabets to ``generate_task``.
_DEFAULT_COLORS: Tuple[str, ...] = COLORS[:4]
_DEFAULT_SYMBOLS: Tuple[str, ...] = SYMBOLS[:4]

#: The exhaustive uniqueness check is attempted only when the
#: search is plausibly tractable: small grids, or few symmetry
#: classes (structural pinning), or a tiling rule on a medium
#: grid. Larger grids are labelled non-unique with the reason,
#: without burning the budget on a hopeless count. These bounds
#: are the engine's size boundary, measured by the sweep in the
#: build note -- not a claim that bigger grids are unprovable
#: in principle.
_UNIQUENESS_MAX_CELLS = 25
_UNIQUENESS_MAX_CELLS_TILING = 49
_UNIQUENESS_MAX_CLASSES = 12


def fresh_seed() -> int:
    """A fresh random seed, from the operating system's randomness."""
    return secrets.randbits(31)


def _rng_for(seed: Optional[int]) -> Tuple[random.Random, int]:
    """The random generator and the effective seed for a run.

    ``seed=None`` means a fresh random seed every run.
    """
    effective = fresh_seed() if seed is None else int(seed)
    if effective < 0:
        raise ValueError(f"seed must be a non-negative integer, got {seed!r}")
    return random.Random(effective), effective


# ---------------------------------------------------------------------------
# Shape families: shape cells first, fill second.
# ---------------------------------------------------------------------------

def _shape_cells(rng: random.Random, width: int, height: int,
                 kind: str) -> set:
    """The filled positions of a shape of family ``kind``.

    Every family returns a non-empty connected set of cells
    inside the grid. ``irregular`` is a random walk blob: it
    starts from one cell and grows by side steps, so the result
    is connected but has no regular outline.
    """
    if kind == "rectangle_solid":
        x0 = rng.randrange(width)
        x1 = rng.randrange(x0, width)
        y0 = rng.randrange(height)
        y1 = rng.randrange(y0, height)
        return {(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1)}
    if width == 1 and height == 1:
        return {(0, 0)}
    if kind in ("rectangle_hollow", "ring"):
        if width < 2 or height < 2:
            return {(x, y) for x in range(width) for y in range(height)}
        x0 = rng.randrange(max(1, width - 1))
        x1 = rng.randrange(x0 + 1, width)
        y0 = rng.randrange(max(1, height - 1))
        y1 = rng.randrange(y0 + 1, height)
        cells = set()
        for x in range(x0, x1 + 1):
            cells.add((x, y0))
            cells.add((x, y1))
        for y in range(y0, y1 + 1):
            cells.add((x0, y))
            cells.add((x1, y))
        return cells
    if kind == "pyramid":
        rows = rng.randint(2, height) if height >= 2 else 1
        apex_x = rng.randrange(width)
        y0 = rng.randrange(height - rows + 1)
        cells = set()
        for i in range(rows):
            y = y0 + i
            for x in range(apex_x - i, apex_x + i + 1):
                if 0 <= x < width:
                    cells.add((x, y))
        return cells
    if kind == "cross":
        cx = rng.randrange(width)
        cy = rng.randrange(height)
        cells = {(cx, y) for y in range(height)}
        cells |= {(x, cy) for x in range(width)}
        return cells
    if kind == "line":
        if rng.random() < 0.5:
            y = rng.randrange(height)
            x0 = rng.randrange(width)
            x1 = rng.randrange(x0, width)
            return {(x, y) for x in range(x0, x1 + 1)}
        x = rng.randrange(width)
        y0 = rng.randrange(height)
        y1 = rng.randrange(y0, height)
        return {(x, y) for y in range(y0, y1 + 1)}
    if kind == "l_shape":
        cx = rng.randrange(width)
        cy = rng.randrange(height)
        cells = {(cx, y) for y in range(cy, height)}
        cells |= {(x, cy) for x in range(cx, width)}
        return cells
    if kind == "irregular":
        # Random connected blob by side-step growth.
        target = rng.randint(3, max(3, (width * height) // 2))
        start = (rng.randrange(width), rng.randrange(height))
        cells = {start}
        frontier = [start]
        while len(cells) < target and frontier:
            cx, cy = frontier[rng.randrange(len(frontier))]
            dx, dy = rng.choice([(1, 0), (-1, 0), (0, 1), (0, -1)])
            nxt = (cx + dx, cy + dy)
            if 0 <= nxt[0] < width and 0 <= nxt[1] < height and nxt not in cells:
                cells.add(nxt)
                frontier.append(nxt)
            if rng.random() < 0.25:
                frontier.remove((cx, cy))
        return cells
    if kind == "checker":
        x0 = rng.randrange(width)
        x1 = rng.randrange(x0, width)
        y0 = rng.randrange(height)
        y1 = rng.randrange(y0, height)
        return {(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1)
                if (x + y) % 2 == 0}
    if kind == "diagonal":
        band = rng.randint(1, 2)
        offset = rng.randrange(-height, width)
        return {(x, y) for x in range(width) for y in range(height)
                if 0 <= (x - y - offset) < band}
    raise ValueError(f"unknown shape kind {kind!r}")


def _shape_is_symmetric(cells: set, width: int, height: int,
                        axis: str) -> bool:
    """True iff the cell SET mirrors itself on ``axis``."""
    if axis == "vertical":
        return all((width - 1 - x, y) in cells for (x, y) in cells)
    if axis == "horizontal":
        return all((x, height - 1 - y) in cells for (x, y) in cells)
    return (_shape_is_symmetric(cells, width, height, "vertical")
            and _shape_is_symmetric(cells, width, height, "horizontal"))


def _mirror_both_axes(cells: set, width: int, height: int) -> set:
    """The cell set mirrored on both axes: the result is
    symmetric on vertical, horizontal and both."""
    out = set(cells)
    out |= {(width - 1 - x, y) for (x, y) in cells}
    out |= {(x, height - 1 - y) for (x, y) in cells}
    out |= {(width - 1 - x, height - 1 - y) for (x, y) in cells}
    return out


# ---------------------------------------------------------------------------
# Filling: assign colours/symbols to the shape cells.
# ---------------------------------------------------------------------------

def _fill(rng: random.Random, cells: set, width: int, height: int,
          colors: Sequence[str], symbols: Sequence[str],
          structural: Sequence[Rule]) -> Optional[Drawing]:
    """One random fill of ``cells``, honouring the structural
    rules (symmetry / tiling / equal division) by construction.
    Returns None if the fill cannot meet a structural rule. The
    fill is checked with the ONE rule checker
    (``engine.rules.check_rule``) -- the same checker that
    verifies model answers -- so generation and verification
    cannot disagree about what a rule means."""
    cells = sorted(cells)
    assign: Dict[Tuple[int, int], Tuple[str, str]] = {}

    equal = [r for r in structural if r.kind == "equal_division"]
    if equal:
        rule = equal[0]
        target = rule.get("target")
        values = rule.get("values").split(",")
        each = int(rule.get("each"))
        if len(values) * each != len(cells):
            return None
        bag: List[str] = []
        for v in values:
            bag.extend([v] * each)
        rng.shuffle(bag)
        for (x, y), v in zip(cells, bag):
            if target == "color":
                assign[(x, y)] = (v, rng.choice(symbols))
            else:
                assign[(x, y)] = (rng.choice(colors), v)
    else:
        for (x, y) in cells:
            assign[(x, y)] = (rng.choice(colors), rng.choice(symbols))

    for rule in structural:
        if rule.kind == "symmetry":
            axis = rule.get("axis")
            axes = ("vertical", "horizontal") if axis == "both" else (axis,)
            for (x, y) in list(assign):
                for ax in axes:
                    mx = width - 1 - x if ax == "vertical" else x
                    my = height - 1 - y if ax == "horizontal" else y
                    if (mx, my) in assign:
                        assign[(mx, my)] = assign[(x, y)]
                    elif (mx, my) in cells:
                        assign[(mx, my)] = assign[(x, y)]
            # A symmetric fill needs the mirrored cells to exist;
            # if the shape is not symmetric, the rule cannot hold.
            if not _shape_is_symmetric(set(cells), width, height, axis):
                return None
        if rule.kind == "tiling":
            px, py = int(rule.get("period_x")), int(rule.get("period_y"))
            for (x, y) in list(assign):
                for (ox, oy) in ((px, 0), (0, py), (px, py)):
                    if (x + ox, y + oy) in assign:
                        assign[(x + ox, y + oy)] = assign[(x, y)]
    blocks = [Block(x=x, y=y, color=c, symbol=s)
              for (x, y), (c, s) in assign.items()]
    drawing = Drawing.from_cells(width, height, blocks)
    for rule in structural:
        if not check_rule(rule, drawing).satisfied:
            return None
    return drawing


def _exact_percentage(n: int, total: int) -> Optional[int]:
    """The percentage ``p`` (1..99) whose half-up required count
    for ``total`` filled cells is exactly ``n``, or None when no
    such ``p`` exists. Exact integer arithmetic: the float
    ``round(100*n/total)`` can disagree, so it is never used."""
    if total <= 0 or n <= 0 or n >= total:
        return None
    from .rules import percent_to_count
    for p in range(1, 100):
        if percent_to_count(p, total) == n:
            return p
    return None


def _derive_count_rule(rng: random.Random, drawing: Drawing,
                       colors: Sequence[str],
                       symbols: Sequence[str]) -> Rule:
    """A count rule read off the finished drawing: it holds by
    construction, because its number IS the drawing's number."""
    target = rng.choice(["color", "symbol"])
    if target == "color":
        value = rng.choice(drawing.colors_used() or list(colors))
        n = drawing.count_by_color(value)
    else:
        value = rng.choice(drawing.symbols_used() or list(symbols))
        n = drawing.count_by_symbol(value)
    return Rule("count", rule_params(
        "count", target=target, value=value, n=str(n), op="=="))


def _derive_percentage_rule(rng: random.Random, drawing: Drawing,
                            colors: Sequence[str],
                            symbols: Sequence[str]) -> Optional[Rule]:
    if drawing.n_filled < 2:
        return None
    target = rng.choice(["color", "symbol"])
    if target == "color":
        value = rng.choice(drawing.colors_used() or list(colors))
        n = drawing.count_by_color(value)
    else:
        value = rng.choice(drawing.symbols_used() or list(symbols))
        n = drawing.count_by_symbol(value)
    p = _exact_percentage(n, drawing.n_filled)
    if p is None:
        return None
    return Rule("percentage", rule_params(
        "percentage", target=target, value=value, p=str(p), op="=="))


def _derive_mixed_rule(rng: random.Random, drawing: Drawing) -> Optional[Rule]:
    """A mixed rule read off the finished drawing."""
    target = rng.choice(["color", "symbol"])
    pool_vals = (drawing.colors_used() if target == "color"
                 else drawing.symbols_used())
    if len(pool_vals) < 2:
        return None
    val_a, val_b = rng.sample(list(pool_vals), 2)
    pick = (drawing.count_by_color if target == "color"
            else drawing.count_by_symbol)
    n1 = pick(val_a)
    rest = drawing.n_filled - n1
    p2 = _exact_percentage(pick(val_b), rest) if rest else None
    if p2 is None:
        return None
    return Rule("mixed", rule_params(
        "mixed", target=target, value1=val_a, n1=str(n1),
        value2=val_b, p2=str(p2)))


def _derive_equal_division_rule(rng: random.Random, drawing: Drawing,
                                colors: Sequence[str],
                                symbols: Sequence[str]) -> Optional[Rule]:
    """An equal-division rule read off the finished drawing, when
    the drawing's counts divide evenly. Pins a whole multiset --
    the strongest global discriminator the generator derives."""
    target = rng.choice(["color", "symbol"])
    used = (drawing.colors_used() if target == "color"
            else drawing.symbols_used())
    pick = (drawing.count_by_color if target == "color"
            else drawing.count_by_symbol)
    for n_values in (2, 3):
        if len(used) < n_values or drawing.n_filled % n_values != 0:
            continue
        each = drawing.n_filled // n_values
        if each < 1:
            continue
        values = tuple(sorted(rng.sample(list(used), n_values)))
        if all(pick(v) == each for v in values):
            return Rule("equal_division", rule_params(
                "equal_division", target=target,
                values=",".join(values), each=str(each)))
    return None


def _derive_position_rule(rng: random.Random, drawing: Drawing) -> Rule:
    """A position rule read off one filled cell."""
    block = rng.choice(drawing.filled_cells())
    return Rule("position", rule_params(
        "position", x=str(block.x), y=str(block.y),
        color=block.color, symbol=block.symbol))


def _derive_exclusion_rule(rng: random.Random, drawing: Drawing,
                           width: int, height: int) -> Optional[Rule]:
    """An exclusion rule read off the drawing: a rectangle with
    no filled cell, if one exists."""
    for _ in range(30):
        x0 = rng.randrange(width)
        y0 = rng.randrange(height)
        x1 = rng.randrange(x0, width)
        y1 = rng.randrange(y0, height)
        if all(drawing.at(x, y) is None
               for x in range(x0, x1 + 1) for y in range(y0, y1 + 1)):
            return Rule("exclusion", rule_params(
                "exclusion", x0=str(x0), y0=str(y0),
                x1=str(x1), y1=str(y1)))
    return None


def _find_adjacency_ban(rng: random.Random, drawing: Drawing,
                        colors: Sequence[str],
                        symbols: Sequence[str]) -> Optional[Rule]:
    """A ban that actually holds on the drawing, found by search.
    Returns None if no tried ban holds."""
    sides: List[str] = ([f"color:{c}" for c in drawing.colors_used()]
                        + [f"symbol:{s}" for s in drawing.symbols_used()])
    tries = [(a, b, d, r) for a in sides for b in sides
             for d in ("any", "left", "right") for r in (1, 2)]
    rng.shuffle(tries)
    for (a, b, direction, radius) in tries[:40]:
        rule = Rule("adjacency_ban", rule_params(
            "adjacency_ban", first=a, second=b,
            direction=direction, radius=str(radius)))
        if check_rule(rule, drawing).satisfied:
            return rule
    return None


def _find_adjacency_require(rng: random.Random, drawing: Drawing) -> Optional[Rule]:
    """A requirement that actually holds on the drawing (every
    first-side cell has a second-side neighbour)."""
    filled = drawing.filled_cells()
    if not filled:
        return None
    for _ in range(40):
        b = rng.choice(filled)
        neighbours = [drawing.at(nx, ny) for (nx, ny) in
                      ((b.x + 1, b.y), (b.x - 1, b.y),
                       (b.x, b.y + 1), (b.x, b.y - 1))
                      if 0 <= nx < drawing.width and 0 <= ny < drawing.height]
        others = [o for o in neighbours if o is not None]
        if not others:
            continue
        o = rng.choice(others)
        first = f"color:{b.color}" if rng.random() < 0.5 else f"symbol:{b.symbol}"
        second = f"color:{o.color}" if rng.random() < 0.5 else f"symbol:{o.symbol}"
        rule = Rule("adjacency_require", rule_params(
            "adjacency_require", first=first, second=second,
            direction="any", radius="1"))
        if check_rule(rule, drawing).satisfied:
            return rule
    return None


def _derive_rule(kind: str, rng: random.Random, drawing: Drawing,
                 width: int, height: int,
                 colors: Sequence[str],
                 symbols: Sequence[str]) -> Optional[Rule]:
    """Derive one rule of ``kind`` from the finished drawing.
    Returns None when no rule of that kind can be derived from
    this drawing (the caller retries with another kind or
    another attempt -- it never issues a different kind in its
    place silently)."""
    if kind == "count":
        return _derive_count_rule(rng, drawing, colors, symbols)
    if kind == "percentage":
        return _derive_percentage_rule(rng, drawing, colors, symbols)
    if kind == "mixed":
        return _derive_mixed_rule(rng, drawing)
    if kind == "equal_division":
        return _derive_equal_division_rule(rng, drawing, colors, symbols)
    if kind == "adjacency_ban":
        return _find_adjacency_ban(rng, drawing, colors, symbols)
    if kind == "adjacency_require":
        return _find_adjacency_require(rng, drawing)
    if kind == "position":
        return _derive_position_rule(rng, drawing)
    if kind == "exclusion":
        return _derive_exclusion_rule(rng, drawing, width, height)
    return None


# ---------------------------------------------------------------------------
# Structural rule candidates (chosen before filling, because they
# constrain the fill).
# ---------------------------------------------------------------------------

#: Kinds whose rules constrain the fill and must therefore be
#: chosen before filling.
_STRUCTURAL_KINDS = ("symmetry", "tiling", "equal_division", "construction")

#: Kinds whose rules are derived from the finished drawing.
_DERIVABLE_KINDS = ("count", "percentage", "mixed", "equal_division",
                    "adjacency_ban", "adjacency_require", "position",
                    "exclusion")

#: Maximum distinct rules of one structural kind one task can
#: carry. Equal division and construction are capped at 1: two
#: different equal divisions (or two pyramids) on one drawing
#: are not supported -- requesting more fails loudly instead of
#: being silently replaced.
_STRUCTURAL_CAP = {"symmetry": 3, "tiling": 2,
                   "equal_division": 1, "construction": 1}


def _structural_candidates(kind_name: str, rng: random.Random,
                           cells: set, width: int, height: int,
                           kind: str,
                           palette_colors: Sequence[str],
                           palette_symbols: Sequence[str]) -> List[Rule]:
    """Distinct candidate rules of structural kind ``kind_name``
    that this shape could support. Empty when the kind cannot be
    built on this shape."""
    if kind_name == "construction":
        if kind != "pyramid":
            return []
        apex = min(x for (x, y) in cells)
        top_y = min(y for (x, y) in cells)
        rows = max(y for (x, y) in cells) - top_y + 1
        apex_x = next(x for (x, y) in cells if y == top_y)
        return [Rule("construction", rule_params(
            "construction", shape="pyramid", apex_x=str(apex_x),
            apex_y=str(top_y), rows=str(rows)))]
    if kind_name == "symmetry":
        if len(cells) < 2:
            return []
        out = []
        for axis in ("vertical", "horizontal", "both"):
            if _shape_is_symmetric(cells, width, height, axis):
                out.append(Rule("symmetry", rule_params(
                    "symmetry", axis=axis)))
        return out
    if kind_name == "tiling":
        out = []
        seen = set()
        for _ in range(8):
            px, py = rng.randint(1, 2), rng.randint(1, 2)
            if (px, py) in seen:
                continue
            seen.add((px, py))
            # Only a tiling with a real shifted partner cell
            # inside the shape is about something; otherwise
            # the rule would hold vacuously.
            has_partner = any(
                (x + px, y) in cells or (x, y + py) in cells
                or (x + px, y + py) in cells for (x, y) in cells)
            if has_partner:
                out.append(Rule("tiling", rule_params(
                    "tiling", period_x=str(px), period_y=str(py))))
            if len(out) >= _STRUCTURAL_CAP["tiling"]:
                break
        return out
    if kind_name == "equal_division":
        for n_values in rng.sample([2, 3], 2):
            if len(cells) % n_values != 0 or len(cells) // n_values < 1:
                continue
            target = rng.choice(["color", "symbol"])
            values = (palette_colors if target == "color"
                      else palette_symbols)
            chosen_values = rng.sample(values, min(n_values, len(values)))
            if len(chosen_values) != n_values:
                continue
            return [Rule("equal_division", rule_params(
                "equal_division", target=target,
                values=",".join(chosen_values),
                each=str(len(cells) // n_values)))]
        return []
    return []

# ---------------------------------------------------------------------------
# Task generation.
# ---------------------------------------------------------------------------

def generate_task(
    seed: Optional[int] = None,
    width: Optional[int] = None,
    height: Optional[int] = None,
    shape_kind: Optional[str] = None,
    rule_kinds: Optional[Sequence[str]] = None,
    n_rules: Optional[int] = None,
    symbol_mode: Optional[str] = None,
    colors: Optional[Sequence[str]] = None,
    symbols: Optional[Sequence[str]] = None,
    unique_loop: bool = True,
    node_budget: int = DEFAULT_NODE_BUDGET,
    time_budget_s: float = DEFAULT_TIME_BUDGET_S,
    max_discriminators: int = MAX_DISCRIMINATORS,
    loop_time_budget_s: float = 30.0,
) -> Task:
    """Generate one fresh task (drawing + rules + ideal drawing).

    ``seed=None`` (default) uses a fresh random seed every run.
    ``width`` / ``height`` are arbitrary positive integers; when
    omitted they are drawn at random. ``shape_kind`` and
    ``rule_kinds`` may be fixed by the caller or drawn at random.
    ``n_rules`` defaults to a random 2..4 -- never below the
    minimum task strength (``MIN_RULES`` = 2); requesting fewer
    raises ValueError, because a single-rule task is degenerate
    by the spec. A grid too small to hold ``MIN_FILLED_CELLS``
    filled cells raises ValueError for the same reason.

    The issued task honours the request exactly: the requested
    shape family (when given), exactly ``n_rules`` rules PLUS
    any discriminating rules the uniqueness loop adds (those are
    recorded in the task, and the id reflects the ISSUED rules),
    every rule kind drawn from ``rule_kinds`` (when given) with
    every requested kind present at least once. A request that
    cannot be built within the attempt budget raises RuntimeError
    -- a generation failure, never a silently different task. A
    ``construction`` request with an explicitly non-pyramid shape
    is a contradictory request and raises ValueError at once.

    Uniqueness (``unique_loop=True``, the default): after the
    rule set is built, the GENERATE -> CHECK -> ADD RULE loop
    runs (see ``engine/uniqueness.py``). The issued task is
    UNIQUE only when the loop proves exactly one solution;
    otherwise it is issued as NON-UNIQUE with the reason in
    ``task.uniqueness_detail``. The loop is attempted only where
    the exhaustive check is plausibly tractable (small grids,
    few symmetry classes, or a tiling rule on a medium grid);
    larger grids are labelled non-unique without burning the
    budget. ``unique_loop=False`` skips the loop (the task is
    issued non-unique, method ``"not-checked"``) -- for
    measurement only, never for issued tasks.

    DETERMINISM (Round 6): a fixed ``seed`` reproduces the
    same task. The generation decisions depend on the seed and
    on NODE budgets only -- the ``time_budget_s`` /
    ``loop_time_budget_s`` parameters are accepted for call
    compatibility but never cut a search or end the uniqueness
    loop (a wall-clock cut made the same seed issue 5 rules
    with ~zero budgets and 19 with huge ones; see
    ``engine/uniqueness.py``).

    The returned task is COMPLETE: its canonical description
    and full-precision prompt are filled in by the text engine,
    it has passed the never-asks-without-ideal gate
    (:func:`engine.verify.validate_task_complete`) and the
    measured difficulty floor (at least ``MIN_RULES`` rules, at
    least ``MIN_FILLED_CELLS`` filled cells, no one-cell mutant
    scores 1.0) before it is issued. Before the task is issued
    it also passes the feasibility gate
    (:func:`engine.rules.validate_rule_set` with its own drawing
    as witness) and every rule is checked against the ideal
    drawing with the one rule checker. Raises ValueError on bad
    parameters.
    """
    rng, effective_seed = _rng_for(seed)
    if width is not None and int(width) <= 0:
        raise ValueError(f"grid size must be positive, got {width}x{height}")
    if height is not None and int(height) <= 0:
        raise ValueError(f"grid size must be positive, got {width}x{height}")
    if width is not None and height is not None \
            and int(width) * int(height) < MIN_FILLED_CELLS:
        raise ValueError(
            f"a {width}x{height} grid cannot hold the minimum "
            f"{MIN_FILLED_CELLS} filled cells")
    if shape_kind is not None and shape_kind not in SHAPE_KINDS:
        raise ValueError(f"unknown shape kind {shape_kind!r}")
    if symbol_mode is not None and symbol_mode not in ("constrained", "unconstrained"):
        raise ValueError(f"unknown symbol mode {symbol_mode!r}")
    wanted = list(rule_kinds) if rule_kinds else None
    if wanted is not None:
        for k in wanted:
            if k not in RULE_KINDS:
                raise ValueError(f"unknown rule kind {k!r}")
        if len(set(wanted)) != len(wanted):
            raise ValueError(
                f"rule_kinds must not repeat a kind: {wanted!r}")
    n_wanted = int(n_rules) if n_rules is not None else rng.randint(MIN_RULES, 4)
    if n_wanted < MIN_RULES:
        raise ValueError(
            f"a task needs at least {MIN_RULES} rules "
            f"(minimum task strength); got n_rules={n_wanted}")
    if wanted is not None and n_wanted < len(set(wanted)):
        raise ValueError(
            f"n_rules={n_wanted} cannot cover the {len(set(wanted))} "
            f"requested rule kinds {wanted!r}")
    if wanted is not None and "construction" in wanted \
            and shape_kind is not None and shape_kind != "pyramid":
        raise ValueError(
            "a construction rule needs a pyramid shape, but shape_kind "
            f"was requested as {shape_kind!r}")

    for _attempt in range(_MAX_ATTEMPTS):
        task = _try_generate_task(
            rng, effective_seed, width, height, shape_kind, wanted,
            n_wanted, symbol_mode, colors, symbols,
            unique_loop=unique_loop, node_budget=node_budget,
            time_budget_s=time_budget_s,
            max_discriminators=max_discriminators,
            loop_time_budget_s=loop_time_budget_s)
        if task is not None:
            # Complete the task: texts from the text engine, then
            # the never-asks-without-ideal gate before issuing.
            from .textgen import describe, prompt
            from .verify import validate_task_complete

            task.description = describe(task)
            task.prompt = prompt(task)
            validate_task_complete(task)
            return task
    raise RuntimeError(
        f"could not build a task honouring the request "
        f"(shape={shape_kind!r}, rule_kinds={wanted!r}, "
        f"n_rules={n_wanted}) within {_MAX_ATTEMPTS} attempts; "
        f"the request may be unbuildable on this grid")


def _uniqueness_attemptable(rules: Sequence[Rule], width: int,
                            height: int) -> Tuple[bool, str]:
    """Whether the exhaustive uniqueness check is worth
    attempting on this grid + rule set. Small grids always;
    medium grids with few symmetry classes (structural pinning)
    or a tiling rule; larger grids are labelled non-unique
    without burning the budget. Returns (attemptable, reason)."""
    from .uniqueness import _symmetry_classes

    n_cells = width * height
    if n_cells <= _UNIQUENESS_MAX_CELLS:
        return True, ""
    n_classes = len(_symmetry_classes(rules, width, height))
    if n_classes <= _UNIQUENESS_MAX_CLASSES:
        return True, ""
    if n_cells <= _UNIQUENESS_MAX_CELLS_TILING and any(
            r.kind == "tiling" for r in rules):
        return True, ""
    return False, (f"exhaustive check infeasible at {width}x{height} "
                   f"({n_cells} cells, {n_classes} symmetry classes): "
                   f"size boundary is {_UNIQUENESS_MAX_CELLS} cells, "
                   f"or {_UNIQUENESS_MAX_CELLS_TILING} cells with a "
                   f"tiling rule, or at most "
                   f"{_UNIQUENESS_MAX_CLASSES} symmetry classes")


def _try_generate_task(
    rng: random.Random, effective_seed: int,
    width: Optional[int], height: Optional[int],
    shape_kind: Optional[str], wanted: Optional[List[str]],
    n_wanted: int, symbol_mode: Optional[str],
    colors: Optional[Sequence[str]], symbols: Optional[Sequence[str]],
    unique_loop: bool, node_budget: int, time_budget_s: float,
    max_discriminators: int, loop_time_budget_s: float,
) -> Optional[Task]:
    """One generation attempt. Returns the task, or None when this
    attempt cannot honour the request (the caller retries with
    fresh randomness). Nothing is issued from here without passing
    the feasibility gate, the uniqueness loop and the difficulty
    floor."""
    w = int(width) if width is not None else rng.randint(3, 13)
    h = int(height) if height is not None else rng.randint(3, 13)
    kind = shape_kind or rng.choice(SHAPE_KINDS)
    mode = symbol_mode or rng.choice(["constrained", "unconstrained"])
    palette_colors = list(colors) if colors else list(_DEFAULT_COLORS)
    palette_symbols = list(symbols) if symbols else list(_DEFAULT_SYMBOLS)
    if mode == "unconstrained":
        palette_symbols = list(dict.fromkeys(list(palette_symbols) + list(LETTERS[:4])))

    # A requested construction shape is a pyramid: the shape
    # family follows the requested rule kind.
    if wanted is not None and "construction" in wanted:
        kind = "pyramid"
    cells = _shape_cells(rng, w, h, kind)
    if not cells:
        return None
    if len(cells) < MIN_FILLED_CELLS:
        # Minimum task strength: no 1-2 cell tasks. The attempt
        # fails; a bigger shape will be tried next attempt.
        return None
    # A symmetry rule needs a symmetric shape to be about.
    # When symmetry was explicitly asked for, the shape is
    # mirrored on both axes, so every symmetry axis holds.
    # Otherwise shapes are mirrored about the vertical axis on a
    # share of runs, so the kind is genuinely exercised instead
    # of almost never occurring.
    if wanted is not None and "symmetry" in wanted:
        cells = _mirror_both_axes(cells, w, h)
    elif rng.random() < 0.35:
        cells = cells | {(w - 1 - x, y) for (x, y) in cells}
    # A tiling rule needs a shape with a shifted partner cell;
    # a solid rectangle always has one, so force that shape when
    # tiling was explicitly asked for and no shape family was
    # explicitly requested.
    if wanted is not None and "tiling" in wanted \
            and shape_kind is None and kind != "pyramid":
        cells = _shape_cells(rng, w, h, "rectangle_solid")
        if not cells:
            return None

    # Structural rules constrain the fill, so they are chosen
    # before filling. In requested mode every requested
    # structural kind must contribute at least one rule; in
    # random mode the first kind in shuffled order that can be
    # built wins -- kinds compete equally.
    structural: List[Rule] = []
    structural_extras: Dict[str, List[Rule]] = {}
    if wanted is None:
        order = list(_STRUCTURAL_KINDS)
        rng.shuffle(order)
        for kind_name in order:
            candidates = _structural_candidates(
                kind_name, rng, cells, w, h, kind,
                palette_colors, palette_symbols)
            if candidates:
                structural = [candidates[0]]
                break
    else:
        for kind_name in dict.fromkeys(
                k for k in wanted if k in _STRUCTURAL_KINDS):
            candidates = _structural_candidates(
                kind_name, rng, cells, w, h, kind,
                palette_colors, palette_symbols)
            if not candidates:
                return None
            structural.append(candidates[0])
        # Further distinct rules of a requested structural kind
        # (e.g. a second symmetry axis) are kept as extras: they
        # may fill remaining slots below, up to the kind's cap.
        # A kind with no further distinct candidate simply has
        # no extras; the attempt then fails if the count cannot
        # be reached any other way.
        for kind_name in dict.fromkeys(
                k for k in wanted if k in _STRUCTURAL_KINDS):
            candidates = _structural_candidates(
                kind_name, rng, cells, w, h, kind,
                palette_colors, palette_symbols)
            rest = [c for c in candidates if c not in structural]
            cap = _STRUCTURAL_CAP[kind_name]
            have = sum(1 for r in structural if r.kind == kind_name)
            structural_extras[kind_name] = rest[:max(0, cap - have)]

    drawing: Optional[Drawing] = None
    for _ in range(_MAX_FILL_ATTEMPTS):
        candidate = _fill(rng, cells, w, h, palette_colors,
                          palette_symbols, structural)
        if candidate is not None:
            drawing = candidate
            break
    if drawing is None:
        # Structural rules could not be met on this shape: the
        # attempt fails. Structural rules are never dropped to
        # fill freely -- that would silently change the task.
        return None

    rules: List[Rule] = list(structural)
    # The remaining rules are derived from the finished drawing,
    # so each one holds by construction. Kinds come from the
    # request when one was given, else from the derivable pool.
    # A kind that cannot be derived from this drawing is skipped
    # for this attempt; if the attempt cannot reach n_wanted
    # rules it fails and is retried -- never padded with a
    # different kind than requested.
    if wanted is not None:
        allowed = [k for k in wanted if k in _DERIVABLE_KINDS]
    else:
        allowed = list(_DERIVABLE_KINDS)
    for _pass in range(12):
        if len(rules) >= n_wanted:
            break
        progressed = False
        # First: further distinct rules of a requested structural
        # kind (e.g. a second symmetry axis).
        for kind_name in list(structural_extras):
            if len(rules) >= n_wanted:
                break
            extras = structural_extras.get(kind_name, [])
            while extras and len(rules) < n_wanted:
                cand = extras.pop(0)
                if cand not in rules:
                    rules.append(cand)
                    progressed = True
        rng.shuffle(allowed)
        for k in allowed:
            if len(rules) >= n_wanted:
                break
            rule = _derive_rule(k, rng, drawing, w, h,
                                palette_colors, palette_symbols)
            if rule is not None and rule not in rules:
                rules.append(rule)
                progressed = True
        if not progressed:
            break
    if len(rules) < n_wanted:
        return None
    if wanted is not None:
        # Every requested kind must be present at least once.
        present = {r.kind for r in rules}
        if any(k not in present for k in wanted):
            return None
        if any(r.kind not in wanted for r in rules):
            return None
    if len(rules) != n_wanted:
        return None
    # Pinning cap on the base rule set: a task whose rules are
    # half (or more) position rules is transcription, not
    # interaction of global constraints. The attempt fails and is
    # retried; the cap is enforced again at the end, so no path
    # (base, loop, or floor repair) can issue such a task.
    from .uniqueness import position_rule_fraction as _prf
    if _prf(rules) >= 0.5:
        return None
    # Final guard: no rule leaves this function unless it holds
    # on the ideal drawing, checked with the ONE rule checker.
    # A rule that fails here is a generator bug, and the task is
    # not issued.
    for rule in rules:
        if not check_rule(rule, drawing).satisfied:
            return None
    # Feasibility gate, run by the generator itself, with the
    # constructed drawing as witness.
    try:
        validate_rule_set(rules, w, h, palette_symbols, palette_colors,
                          witness=drawing)
    except Exception:
        return None

    # --- Engineered uniqueness: GENERATE -> CHECK -> ADD RULE.
    # Unconstrained mode counts over the EXPANDED domain (one
    # fresh novel-symbol representative): the prompt/scorer
    # allow any symbol, so palette-only uniqueness would be a
    # false claim (see engine/uniqueness.py module docstring).
    unique = False
    uniqueness_method = "not-checked"
    uniqueness_detail = "uniqueness loop skipped by caller"
    position_fraction = 0.0
    global_only = False
    if unique_loop:
        attemptable, reason = _uniqueness_attemptable(rules, w, h)
        if attemptable:
            _enforce = (enforce_uniqueness_expanded
                        if mode == "unconstrained"
                        else enforce_uniqueness)
            rules, report = _enforce(
                rules, drawing, w, h, palette_symbols, palette_colors,
                shape_kind=kind, max_additions=max_discriminators,
                node_budget=node_budget, time_budget_s=time_budget_s,
                loop_time_budget_s=loop_time_budget_s)
            unique = report.unique
            uniqueness_method = report.method
            uniqueness_detail = report.detail
            position_fraction = report.position_rule_fraction
            global_only = report.global_only_unique
        else:
            from .uniqueness import position_rule_fraction as _prf
            uniqueness_method = "unproven"
            uniqueness_detail = reason
            position_fraction = _prf(rules)
    else:
        from .uniqueness import position_rule_fraction as _prf
        position_fraction = _prf(rules)

    def _task_id_for(issued_rules, unique_flag):
        # The task id reflects the ISSUED rules and the uniqueness
        # verdict, so a task can never hide behind the id of a
        # different requested task.
        kinds_part = "-".join(sorted({r.kind for r in issued_rules}))
        uniq_part = "U" if unique_flag else "N"
        return f"T{effective_seed:08x}-{kind}-{kinds_part}-{uniq_part}"

    task = Task(
        task_id=_task_id_for(rules, unique),
        seed=effective_seed,
        width=w,
        height=h,
        shape_kind=kind,
        symbol_mode=mode,
        allowed_symbols=tuple(palette_symbols),
        allowed_colors=tuple(palette_colors),
        rules=tuple(rules),
        ideal=drawing,
        unique=unique,
        uniqueness_method=uniqueness_method,
        uniqueness_detail=uniqueness_detail,
        position_rule_fraction=position_fraction,
        global_only_unique=global_only,
    )

    # --- Minimum task strength: the measured difficulty floor.
    # A floor failure names a concrete one-cell mutant that scores
    # 1.0, so repair it the same way the uniqueness loop repairs a
    # second solution: add a discriminating rule against that
    # mutant and check again (bounded at 4 repairs). Only when no
    # repair is possible does the attempt fail and get retried --
    # never issued weak.
    repaired = False
    for _repair in range(4):
        floor_ok, _floor_reason, _n_checked, mutant = difficulty_floor_ok(task)
        if floor_ok:
            break
        if mutant is None:
            return None
        disc = None
        for cand in find_discriminators(
                drawing, mutant, list(task.rules), w, h,
                palette_symbols, palette_colors, shape_kind=kind):
            if cand.kind == "position" and not position_add_allowed(
                    list(task.rules)):
                continue  # pinning cap: never repair with a
                # position rule that would make positions half
                # or more of the rule set
            # A repair rule must not mention the fresh novel
            # representative: it has to stay fresh for the
            # expanded uniqueness domain.
            if mode == "unconstrained" and rule_mentions_symbol(
                    cand, fresh_novel_symbol(
                        palette_symbols, list(task.rules))):
                continue
            disc = cand
            break
        if disc is None:
            return None
        repaired = True
        new_rules = sorted(list(task.rules) + [disc], key=rule_sort_key)
        task.rules = tuple(new_rules)
        task.task_id = _task_id_for(task.rules, task.unique)
        from .uniqueness import position_rule_fraction as _prf
        task.position_rule_fraction = _prf(task.rules)
    floor_ok, _floor_reason, _n_checked, _mutant = difficulty_floor_ok(task)
    if not floor_ok:
        return None
    if repaired and not task.unique:
        # The repair rules may have made the task unique; refresh
        # the verdict once instead of leaving a stale non-unique
        # label on a now-unique rule set.
        _check = (check_uniqueness_expanded
                  if mode == "unconstrained" else check_uniqueness)
        refresh = _check(
            list(task.rules), drawing, w, h, palette_symbols,
            palette_colors, node_budget=node_budget,
            time_budget_s=time_budget_s)
        if refresh.unique:
            task.unique = True
            task.uniqueness_method = refresh.method
            task.uniqueness_detail = (
                refresh.detail + " (verdict refreshed after floor repair)")
            task.global_only_unique = refresh.global_only_unique
            task.position_rule_fraction = refresh.position_rule_fraction
            task.task_id = _task_id_for(task.rules, True)
    # Final pinning guard: no path may issue a task whose rules
    # are half (or more) position rules.
    from .uniqueness import position_rule_fraction as _prf2
    if _prf2(task.rules) >= 0.5:
        return None
    return task


def generate_full_task(seed: Optional[int] = None, **kwargs) -> Task:
    """Generate one task with its texts filled in by the text
    engine (canonical description + full-precision prompt) and
    the never-asks-without-ideal gate run. Kept as an alias:
    ``generate_task`` itself now returns a complete, gated task."""
    return generate_task(seed=seed, **kwargs)


# ---------------------------------------------------------------------------
# Propagation-constructed tasks: uniqueness by construction at ANY
# size (engine/propagate.py). Three structured families, all built
# witness-first (ideal + rules together) and proven by the
# deterministic forced propagator -- never by enumeration, so
# there is no size cap. The forcing mechanism is the same in all
# three: a single (colour, symbol) token for every filled cell,
# pinned by two equal-division rules (one per target) whose total
# IS the filled-cell count, so the total-filled propagator forces
# every non-excluded cell filled with that token and every other
# cell empty. The structural rule (symmetry / tiling /
# construction) plus a small pinned seed set (position rules for
# filled cells, exclusion rules for empty cells) is what the
# task is ABOUT; the equal-division/count rules are the content
# rules derived from the ideal, as the existing generator does.
#
# Families:
# * "symmetry" -- the ideal is the full grid in one token minus
#   a few (mirrored) exclusion rectangles; a symmetry rule and a
#   few positions on one side seed it.
# * "tiling" -- the ideal is periodic stripes in one token
#   (tiling period = stripe period); one exclusion rectangle per
#   empty stripe and a few positions in a filled stripe seed it.
# * "pyramid" -- the ideal is a pyramid in one token; the
#   construction rule seeds it (positions pin a few pyramid
#   cells; non-pyramid cells are forced empty by the total).
#   Pyramid is available explicitly (family="pyramid") but is
#   NOT in the default rotation: the default path only issues
#   symmetry/tiling-structured tasks, so every default-path
#   task carries a symmetry or tiling rule.
#
# Multi-colour/multi-symbol content (content="multi", Worker B,
# 2026-12-18): symmetry/tiling/pyramid ideals instead carry a
# CORRELATED checkerboard: parity (x+y)%2 selects token
# (colourA, symbolA) or (colourB, symbolB), so the ideal uses
# >=2 colours AND >=2 symbols. Forcing: equal division on both
# targets (each value total/2) restricts filled tokens to the
# 2x2 colour/symbol box and pins the filled total; the four
# adjacency bans (no colour next to itself, no symbol next to
# itself) eliminate the cross tokens (A/SB, B/SA) next to any
# forced cell, so three position seeds cascade the exact token
# across the filled region (adjacency edges, plus mirror edges
# for symmetry and tiling-shift edges for tiling). This needs a
# parity-BALANCED filled region (equal even/odd parity cells)
# that is connected in that cascade graph; each family
# constructs one:
# * symmetry-multi: checkerboard is mirror-invariant only when
#   the mirrored dimension is ODD, so the axis is chosen on an
#   odd dimension (even x even grids cannot host it and return
#   None); mirrored exclusion rects on one side, then parity
#   balanced by excluding mirrored majority-parity pairs (diff
#   moves by 2) and, for a leftover diff of 1, one centre-axis
#   cell. One exclusion per pair suffices: symmetry forces the
#   mirror empty.
# * tiling-multi: EVEN periods on BOTH axes (stripe period 4
#   or 6, cross-axis period 2 -- the tiling checker also pairs
#   cross-axis shifts, and an odd shift flips the checkerboard
#   token; measured as a contradiction before this fix) and
#   even filled-stripe width
#   (2, or 4 for period 6), which keeps the parity diff tiny;
#   any remainder is balanced by excluding that many spread-out
#   majority-parity single cells inside the filled stripes,
#   keeping the adjacency+tiling-shift cascade graph connected.
# * pyramid-multi: a plain pyramid is NEVER parity-balanced
#   (total rows**2, parity diff = rows -- measured, the even-
#   rows guess is wrong), and exclusion holes inside it would
#   contradict the construction rule. So the ideal is an even-
#   rows pyramid plus a row of parity-balancing TEETH below the
#   base: the ``rows`` minority-parity cells under the base,
#   each attached to a base cell. That makes the parity counts
#   exactly equal (total rows*(rows+1)). The complement is
#   covered by merged-column exclusion rectangles (O(width),
#   as in the irregular family), because the construction rule
#   alone no longer pins the filled total to the pyramid.
#   shape_kind stays "pyramid" (the construction rule is the
#   family identity); the teeth are part of the stated rules,
#   not hidden.
# Combined couplings (explicit families only, never in the
# default rotation; always multi content):
# * "symmetry_tiling" -- a symmetry-multi candidate plus a
#   tiling rule period_x=period_y=4 (checkerboard period 2
#   divides 4, so every filled shifted pair matches). Both
#   couplings must hold at once; prove_unique is still the gate.
# * "symmetry_irregular" -- a mirror-symmetric random-walk
#   skyline (odd width) with parity-balanced deviations applied
#   in mirrored pairs (groups of four cells: hole-pair +
#   protrusion-pair of one parity, or two hole/protrusion pairs
#   of opposite parity, so balance and symmetry both survive),
#   checkerboard multi fill, exclusion cover of the complement
#   merged across adjacent columns, symmetry rule + bans +
#   equal division + seeds. shape_kind="irregular".
#   ``deviations`` is allowed for this family too; the applied
#   count is 4*ceil(deviations/4) (0 when deviations=0).
# Limits, honestly: multi symmetry needs an odd dimension;
# multi tiling needs span > period (period 4/6) so very small
# grids return None; multi pyramid needs an even row count >=4
# fitting with its teeth row. In every case a candidate that
# does not prove is discarded and None is returned after the
# bounded attempts -- never a non-unique task, never per-cell
# pinning (position fraction stays far below the 0.5 gate).
# * "irregular" (explicit only, family="irregular"; Worker C,
#   2026-12-12) -- BOUNDED-irregularity: a random-walk skyline
#   (one irregular height per column, no symmetry, no period)
#   plus ``deviations`` parity-balanced boundary deviations
#   (enclosed holes and skyline protrusions, applied in pairs,
#   so the applied count is ``deviations`` or ``deviations+1``),
#   filled as a two-colour checkerboard in one symbol. The
#   empty complement is covered by exclusion rectangles merged
#   across adjacent columns with identical complement intervals
#   -- O(width + deviations) rectangles, NOT O(area) per-cell
#   pinning. Uniqueness is forced by the interaction, not by
#   the cover alone: equal division restricts filled cells to
#   the two colours in equal numbers and pins the filled total
#   (so every non-excluded cell is filled), the two
#   adjacency-ban rules (no colour next to itself) plus three
#   position seeds cascade the checkerboard colouring across
#   the connected filled region, and the exact counts close
#   any remainder. Without the position seeds the colour swap
#   is a second solution (the propagator stalls) -- the seeds
#   are load-bearing, exactly as a symmetry-breaking seed
#   should be. ``shape_kind`` is "irregular" for this family.
#
# ``shape_kind`` on a propagation task is the closest label in
# the fixed enum (the prompt states it in prose); the RULES are
# the authoritative spec, not the label. The default rotation
# never issues "irregular"; only the explicit family does.
#
# NOT covered: EXTREME random irregular shapes (the random-walk
# blob of ``_shape_cells(..., "irregular")``). Such a shape has
# O(area) entropy and no structure for the propagator to
# exploit: content rules alone leave it completely unpinned
# (measured: the propagator stalls with 0 cells forced at
# 13x13/25x25/50x50, and a same-size different blob satisfies
# the same content rules -- see tests/test_propagation.py,
# TestIrregularRefutations), and pinning it would need an
# exclusion cover / position set of size O(boundary runs)
# growing with area -- transcription, not intelligence. The
# bounded-irregularity family above is the honest middle:
# irregular outline + k deviations, proven unique at any size,
# with the rule count growing as O(width + k). Extreme-blob
# uniqueness at large sizes stays unproven (small sizes via
# enumeration, large sizes labelled unproven) -- recorded as
# the honest boundary of this path, not claimed otherwise.
# The reference text is the best KNOWN
# text, not a proven-shortest one: no "proven shortest" /
# "proven minimal" claim is made here or anywhere in this path.
#
# A task from this path is CONFIRMED (see
# ``engine.uniqueness.is_confirmed``): unique=True with
# method="propagation", and the detail records the
# confirmation. If no attempt proves within the bounded
# attempts, None is returned -- a non-unique task is NEVER
# issued from this path.
# ---------------------------------------------------------------------------

#: Bounded attempts per generate_propagation_task call. Each
#: attempt is one fresh random candidate + one propagation
#: proof; failing all of them returns None (an honest miss),
#: never a non-unique task.
_PROPAGATION_MAX_ATTEMPTS = 12

_PROPAGATION_FAMILIES = (
    "symmetry", "tiling", "pyramid", "irregular",
    "symmetry_tiling", "symmetry_irregular",
)

#: Combined-coupling families: explicit only (never in the
#: default rotation) and always multi content.
_PROP_COMBINED_FAMILIES = ("symmetry_tiling", "symmetry_irregular")


def _prop_content_rules(color: str, symbol: str, total: int) -> List[Rule]:
    """Content rules derived from a single-token ideal with
    ``total`` filled cells: equal division (one value, each =
    total) on both targets, plus the matching exact counts.
    The numbers ARE the ideal's numbers, so every rule holds
    by construction."""
    return [
        Rule("equal_division", rule_params(
            "equal_division", target="color", values=color,
            each=str(total))),
        Rule("equal_division", rule_params(
            "equal_division", target="symbol", values=symbol,
            each=str(total))),
        Rule("count", rule_params(
            "count", target="color", value=color, n=str(total),
            op="==")),
        Rule("count", rule_params(
            "count", target="symbol", value=symbol, n=str(total),
            op="==")),
    ]


def _prop_position_rules(drawing: Drawing,
                         cells: Sequence[Tuple[int, int]]) -> List[Rule]:
    """Position rules pinning the given filled cells of the
    ideal (the seed set)."""
    rules = []
    for (x, y) in cells:
        block = drawing.at(x, y)
        if block is not None:
            rules.append(Rule("position", rule_params(
                "position", x=str(x), y=str(y), color=block.color,
                symbol=block.symbol)))
    return rules


def _prop_symmetry_candidate(rng: random.Random, width: int,
                             height: int, colors: Sequence[str],
                             symbols: Sequence[str]
                             ) -> Optional[Tuple[Drawing, List[Rule]]]:
    """One symmetry-structured candidate (ideal, rules)."""
    axis = rng.choice(["vertical", "horizontal"])
    color = rng.choice(list(colors))
    symbol = rng.choice(list(symbols))
    n_rect = rng.randint(2, 4)
    rects: List[Tuple[int, int, int, int]] = []
    excluded: set = set()
    for _ in range(60):
        if len(rects) >= n_rect:
            break
        x0 = rng.randrange(width)
        y0 = rng.randrange(height)
        x1 = min(width - 1, x0 + rng.randint(0, 2))
        y1 = min(height - 1, y0 + rng.randint(0, 2))
        rect = (x0, y0, x1, y1)
        if axis == "vertical":
            mirror = (width - 1 - x1, y0, width - 1 - x0, y1)
        else:
            mirror = (x0, height - 1 - y1, x1, height - 1 - y0)
        new_cells = {(x, y) for y in range(y0, y1 + 1)
                     for x in range(x0, x1 + 1)}
        new_cells |= {(x, y) for y in range(mirror[1], mirror[3] + 1)
                      for x in range(mirror[0], mirror[2] + 1)}
        if len(excluded | new_cells) > (width * height) // 4:
            continue
        if any((x, y) in excluded for (x, y) in new_cells):
            continue
        rects.append(rect)
        excluded |= new_cells
    if not rects:
        return None
    total = width * height - len(excluded)
    if total < MIN_FILLED_CELLS:
        return None
    blocks = [Block(x=x, y=y, color=color, symbol=symbol)
              for y in range(height) for x in range(width)
              if (x, y) not in excluded]
    ideal = Drawing.from_cells(width, height, blocks)
    # Seed positions: three filled cells on one side of the axis.
    filled_cells = {(x, y) for y in range(height) for x in range(width)
                    if (x, y) not in excluded}
    if axis == "vertical":
        side = sorted((x, y) for (x, y) in filled_cells
                      if 2 * x < width - 1)
    else:
        side = sorted((x, y) for (x, y) in filled_cells
                      if 2 * y < height - 1)
    if len(side) < 3:
        side = sorted(filled_cells)
    seed_cells = rng.sample(sorted(side), min(3, len(side)))
    rules: List[Rule] = [
        Rule("symmetry", rule_params("symmetry", axis=axis)),
    ]
    rules.extend(_prop_content_rules(color, symbol, total))
    rules.extend(_prop_position_rules(ideal, seed_cells))
    for (x0, y0, x1, y1) in rects:
        rules.append(Rule("exclusion", rule_params(
            "exclusion", x0=str(x0), y0=str(y0), x1=str(x1),
            y1=str(y1))))
    return ideal, rules


def _prop_tiling_candidate(rng: random.Random, width: int,
                           height: int, colors: Sequence[str],
                           symbols: Sequence[str]
                           ) -> Optional[Tuple[Drawing, List[Rule]]]:
    """One tiling-structured candidate (ideal, rules): periodic
    stripes in one token."""
    color = rng.choice(list(colors))
    symbol = rng.choice(list(symbols))
    vertical = rng.random() < 0.5
    span = width if vertical else height
    period = rng.randint(3, 6)
    if period >= span:
        period = max(2, span // 2)
    if period < 2:
        return None
    filled_width = rng.randint(1, period - 1)
    if vertical:
        filled = {(x, y) for y in range(height) for x in range(width)
                  if x % period < filled_width}
    else:
        filled = {(x, y) for y in range(height) for x in range(width)
                  if y % period < filled_width}
    total = len(filled)
    if total < MIN_FILLED_CELLS or total >= width * height:
        return None
    blocks = [Block(x=x, y=y, color=color, symbol=symbol)
              for (x, y) in sorted(filled)]
    ideal = Drawing.from_cells(width, height, blocks)
    rules: List[Rule] = []
    if vertical:
        rules.append(Rule("tiling", rule_params(
            "tiling", period_x=str(period), period_y="1")))
    else:
        rules.append(Rule("tiling", rule_params(
            "tiling", period_x="1", period_y=str(period))))
    rules.extend(_prop_content_rules(color, symbol, total))
    # Seed positions: three filled cells in the first stripe.
    if vertical:
        seed_cells = [(0, 0), (0, height // 2), (0, height - 1)]
    else:
        seed_cells = [(0, 0), (width // 2, 0), (width - 1, 0)]
    seed_cells = [c for c in seed_cells if c in filled]
    if len(seed_cells) < 3:
        seed_cells = sorted(filled)[:3]
    rules.extend(_prop_position_rules(ideal, seed_cells))
    # One exclusion rectangle per empty stripe.
    if vertical:
        x = filled_width
        while x < width:
            x1 = min(width - 1, x + (period - filled_width) - 1)
            rules.append(Rule("exclusion", rule_params(
                "exclusion", x0=str(x), y0="0", x1=str(x1),
                y1=str(height - 1))))
            x += period
    else:
        y = filled_width
        while y < height:
            y1 = min(height - 1, y + (period - filled_width) - 1)
            rules.append(Rule("exclusion", rule_params(
                "exclusion", x0="0", y0=str(y), x1=str(width - 1),
                y1=str(y1))))
            y += period
    return ideal, rules


def _prop_pyramid_candidate(rng: random.Random, width: int,
                            height: int, colors: Sequence[str],
                            symbols: Sequence[str]
                            ) -> Optional[Tuple[Drawing, List[Rule]]]:
    """One pyramid-structured candidate (ideal, rules)."""
    color = rng.choice(list(colors))
    symbol = rng.choice(list(symbols))
    max_rows = min(height, (width + 1) // 2)
    if max_rows < 2:
        return None
    rows = rng.randint(2, max_rows)
    apex_y = rng.randrange(height - rows + 1)
    apex_x = rng.randrange(rows - 1, width - rows + 1) \
        if width - rows + 1 > rows - 1 else (width - 1) // 2
    cells = _pyramid_cells(apex_x, apex_y, rows)
    cells = [(x, y) for (x, y) in cells
             if 0 <= x < width and 0 <= y < height]
    total = len(cells)
    if total < MIN_FILLED_CELLS:
        return None
    blocks = [Block(x=x, y=y, color=color, symbol=symbol)
              for (x, y) in cells]
    ideal = Drawing.from_cells(width, height, blocks)
    rules: List[Rule] = [
        Rule("construction", rule_params(
            "construction", shape="pyramid", apex_x=str(apex_x),
            apex_y=str(apex_y), rows=str(rows))),
    ]
    rules.extend(_prop_content_rules(color, symbol, total))
    seed_cells = [(apex_x, apex_y),
                  (apex_x - rows + 1, apex_y + rows - 1),
                  (apex_x + rows - 1, apex_y + rows - 1)]
    seed_cells = [c for c in seed_cells if c in set(cells)]
    rules.extend(_prop_position_rules(ideal, seed_cells))
    return ideal, rules


def _prop_connected(filled: set) -> bool:
    """True iff ``filled`` is one side-connected region (the
    checkerboard cascade needs connectivity; a disconnected
    component could stall the propagator and the attempt would
    be discarded, so deviations that disconnect are rejected
    at construction)."""
    if not filled:
        return False
    start = next(iter(filled))
    seen = {start}
    stack = [start]
    while stack:
        x, y = stack.pop()
        for nb in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
            if nb in filled and nb not in seen:
                seen.add(nb)
                stack.append(nb)
    return seen == filled


def _prop_irregular_candidate(rng: random.Random, width: int,
                              height: int, colors: Sequence[str],
                              symbols: Sequence[str],
                              deviations: int
                              ) -> Optional[Tuple[Drawing, List[Rule], Dict[str, int]]]:
    """One bounded-irregularity candidate (ideal, rules, meta).

    Skyline: column heights follow a clamped random walk, so
    the outline is irregular (many distinct heights, no mirror
    symmetry -- symmetric candidates are rejected). Heights are
    then tweaked by +-1 until the checkerboard parity counts
    are equal, which the equal-division rule needs. Deviations
    (enclosed holes with >=3 filled neighbours, and protrusions
    one cell above a column top) are applied in parity-balanced
    pairs -- hole+protrusion of the same parity, or two holes /
    two protrusions of opposite parity -- so parity balance is
    preserved exactly; the applied count is ``deviations`` or
    ``deviations + 1``. Every deviation keeps the filled region
    connected. Returns None when this attempt cannot meet the
    shape discipline (the caller retries; nothing unproven is
    ever issued -- ``prove_unique`` is the gate)."""
    if len(colors) < 2 or not symbols or width < 3 or height < 4:
        return None
    color_a, color_b = rng.sample(list(colors), 2)
    symbol = rng.choice(list(symbols))
    lo = max(2, height // 4)
    hi = max(lo + 1, (3 * height) // 4)
    step = max(2, height // 5)
    heights: List[int] = []
    cur = rng.randint(lo, hi)
    for _x in range(width):
        heights.append(cur)
        cur = max(lo, min(hi, cur + rng.randint(-step, step)))
    if width >= 5 and len(set(heights)) < 3:
        return None

    def filled_of(hs: Sequence[int]) -> set:
        return {(x, y) for x in range(width)
                for y in range(height - hs[x], height)}

    def parity_diff(filled: set) -> int:
        return sum(1 if (x + y) % 2 == 0 else -1 for (x, y) in filled)

    filled = filled_of(heights)
    # Balance checkerboard parity by +-1 height tweaks. Removing
    # a column top cell of majority parity, or adding a cell
    # above a column whose new cell has minority parity, moves
    # the difference one step toward zero.
    for _guard in range(4 * width + 40):
        diff = parity_diff(filled)
        if diff == 0:
            break
        xs = list(range(width))
        rng.shuffle(xs)
        done = False
        for x in xs:
            top = height - heights[x]
            s_top = 1 if (x + top) % 2 == 0 else -1
            if heights[x] > 2 and ((diff > 0 and s_top > 0)
                                   or (diff < 0 and s_top < 0)):
                heights[x] -= 1
                done = True
                break
        if not done:
            for x in xs:
                top = height - heights[x]
                if top >= 1:
                    s_new = 1 if (x + top - 1) % 2 == 0 else -1
                    if (diff > 0 and s_new < 0) or (diff < 0 and s_new > 0):
                        heights[x] += 1
                        done = True
                        break
        if not done:
            return None
        filled = filled_of(heights)
    if parity_diff(filled) != 0 or len(filled) < MIN_FILLED_CELLS:
        return None

    holes: set = set()
    prots: set = set()

    def find_hole(parity: int, exclude: set):
        cands = [
            c for c in filled - holes
            if (c[0] + c[1]) % 2 == parity and c not in exclude
            and sum(nb in filled for nb in
                    ((c[0] + 1, c[1]), (c[0] - 1, c[1]),
                     (c[0], c[1] + 1), (c[0], c[1] - 1))) >= 3]
        return rng.choice(cands) if cands else None

    def find_prot(parity: int, exclude: set):
        cands = []
        for x in range(width):
            ys = [y for (xx, y) in filled if xx == x]
            if not ys:
                continue
            c = (x, min(ys) - 1)
            if (c[1] >= 0 and c not in filled and c not in exclude
                    and (c[0] + c[1]) % 2 == parity):
                cands.append(c)
        return rng.choice(cands) if cands else None

    n_pairs = (int(deviations) + 1) // 2
    for _pair in range(n_pairs):
        applied = False
        for _try in range(200):
            kind = rng.choice(["hole+prot", "hole+hole", "prot+prot"])
            p = rng.randint(0, 1)
            if kind == "hole+prot":
                ops = [("hole", find_hole(p, set())),
                       ("prot", find_prot(p, set()))]
            elif kind == "hole+hole":
                first = find_hole(p, set())
                ops = [("hole", first),
                       ("hole", find_hole(1 - p, {first} if first else set()))]
            else:
                first = find_prot(p, set())
                ops = [("prot", first),
                       ("prot", find_prot(1 - p, {first} if first else set()))]
            if any(c is None for _t, c in ops):
                continue
            new_filled = set(filled)
            for typ, c in ops:
                if typ == "hole":
                    new_filled.discard(c)
                else:
                    new_filled.add(c)
            if len(new_filled) < MIN_FILLED_CELLS \
                    or not _prop_connected(new_filled):
                continue
            for typ, c in ops:
                (holes if typ == "hole" else prots).add(c)
            filled = new_filled
            applied = True
            break
        if not applied:
            return None
    if parity_diff(filled) != 0 or not _prop_connected(filled):
        return None
    # Irregularity discipline: the filled set must not be
    # mirror-symmetric on either axis (that would make it a
    # symmetry task in disguise).
    if _shape_is_symmetric(filled, width, height, "vertical") \
            or _shape_is_symmetric(filled, width, height, "horizontal"):
        return None

    total = len(filled)
    each = total // 2
    ideal = Drawing.from_cells(width, height, [
        Block(x=x, y=y,
              color=color_a if (x + y) % 2 == 0 else color_b,
              symbol=symbol)
        for (x, y) in sorted(filled)])
    rules: List[Rule] = [
        Rule("equal_division", rule_params(
            "equal_division", target="color",
            values=f"{color_a},{color_b}", each=str(each))),
        Rule("equal_division", rule_params(
            "equal_division", target="symbol", values=symbol,
            each=str(total))),
        Rule("count", rule_params(
            "count", target="color", value=color_a, n=str(each),
            op="==")),
        Rule("count", rule_params(
            "count", target="color", value=color_b, n=str(each),
            op="==")),
        Rule("count", rule_params(
            "count", target="symbol", value=symbol, n=str(total),
            op="==")),
        Rule("adjacency_ban", rule_params(
            "adjacency_ban", first=f"color:{color_a}",
            second=f"color:{color_a}", direction="any", radius="1")),
        Rule("adjacency_ban", rule_params(
            "adjacency_ban", first=f"color:{color_b}",
            second=f"color:{color_b}", direction="any", radius="1")),
    ]
    # Exclusion cover of the complement: per column, the empty
    # intervals; adjacent columns with identical interval sets
    # merge into wider rectangles. O(width + deviations) rules.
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
    n_rects = 0
    x = 0
    while x < width:
        x1 = x
        while x1 + 1 < width and comp[x1 + 1] == comp[x]:
            x1 += 1
        for (y0, y1) in comp[x]:
            rules.append(Rule("exclusion", rule_params(
                "exclusion", x0=str(x), y0=str(y0), x1=str(x1),
                y1=str(y1))))
            n_rects += 1
        x = x1 + 1
    # Three position seeds break the colour-swap symmetry and
    # start the adjacency cascade.
    rules.extend(_prop_position_rules(
        ideal, rng.sample(sorted(filled), 3)))
    meta = {
        "deviations_applied": len(holes) + len(prots),
        "holes": len(holes),
        "protrusions": len(prots),
        "exclusion_rects": n_rects,
        "distinct_heights": len(set(heights)),
    }
    return ideal, rules, meta


# ---------------------------------------------------------------------------
# Multi-colour/multi-symbol propagation candidates (content="multi")
# and the combined-coupling families. See the section comment above
# for the forcing mechanism and its limits. Every builder returns
# (ideal, rules, meta) or None; prove_unique in the caller is the
# only issuance gate.
# ---------------------------------------------------------------------------

def _parity_diff(filled: set) -> int:
    """Even-parity minus odd-parity cell count of ``filled``."""
    return sum(1 if (x + y) % 2 == 0 else -1 for (x, y) in filled)


def _prop_multi_tokens(rng: random.Random, colors: Sequence[str],
                       symbols: Sequence[str]
                       ) -> Optional[Tuple[str, str, str, str]]:
    """(colourA, colourB, symbolA, symbolB) or None when the
    palette cannot supply two of each."""
    if len(colors) < 2 or len(symbols) < 2:
        return None
    color_a, color_b = rng.sample(list(colors), 2)
    symbol_a, symbol_b = rng.sample(list(symbols), 2)
    return color_a, color_b, symbol_a, symbol_b


def _prop_checkerboard_ideal(width: int, height: int, filled: set,
                             tokens: Tuple[str, str, str, str]
                             ) -> Drawing:
    """Correlated checkerboard: even parity -> (colourA, symbolA),
    odd parity -> (colourB, symbolB)."""
    color_a, color_b, symbol_a, symbol_b = tokens
    return Drawing.from_cells(width, height, [
        Block(x=x, y=y,
              color=color_a if (x + y) % 2 == 0 else color_b,
              symbol=symbol_a if (x + y) % 2 == 0 else symbol_b)
        for (x, y) in sorted(filled)])


def _prop_multi_content_rules(tokens: Tuple[str, str, str, str],
                              total: int) -> List[Rule]:
    """Content rules for a parity-balanced checkerboard ideal
    with ``total`` (even) filled cells: equal division on both
    targets (each value total/2), the four matching exact
    counts, and the four adjacency bans (no colour or symbol
    next to itself) that eliminate the cross tokens."""
    color_a, color_b, symbol_a, symbol_b = tokens
    each = total // 2
    rules: List[Rule] = [
        Rule("equal_division", rule_params(
            "equal_division", target="color",
            values=f"{color_a},{color_b}", each=str(each))),
        Rule("equal_division", rule_params(
            "equal_division", target="symbol",
            values=f"{symbol_a},{symbol_b}", each=str(each))),
    ]
    for target, value in (("color", color_a), ("color", color_b),
                          ("symbol", symbol_a), ("symbol", symbol_b)):
        rules.append(Rule("count", rule_params(
            "count", target=target, value=value, n=str(each),
            op="==")))
    for side in (f"color:{color_a}", f"color:{color_b}",
                 f"symbol:{symbol_a}", f"symbol:{symbol_b}"):
        rules.append(Rule("adjacency_ban", rule_params(
            "adjacency_ban", first=side, second=side,
            direction="any", radius="1")))
    return rules


def _prop_cascade_connected(
        filled: set,
        extra_offsets: Sequence[Tuple[int, int]] = ()) -> bool:
    """True iff ``filled`` is connected via side adjacency plus
    the given extra edges (tiling shifts / mirror jumps are
    handled by their own builders). The checkerboard cascade
    needs this connectivity; a disconnected component could
    stall the propagator, so candidates that disconnect are
    rejected at construction."""
    if not filled:
        return False
    offsets = [(1, 0), (-1, 0), (0, 1), (0, -1)] + list(extra_offsets)
    start = next(iter(filled))
    seen = {start}
    stack = [start]
    while stack:
        x, y = stack.pop()
        for dx, dy in offsets:
            nb = (x + dx, y + dy)
            if nb in filled and nb not in seen:
                seen.add(nb)
                stack.append(nb)
    return seen == filled


def _prop_exclusion_cover_rules(filled: set, width: int, height: int
                                ) -> Tuple[List[Rule], int]:
    """Exclusion cover of the complement of ``filled``: per
    column the empty intervals, adjacent columns with identical
    interval sets merged into wider rectangles (the irregular
    family's cover). O(width + deviations) rules, not O(area)
    per-cell pinning."""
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
                "exclusion", x0=str(x), y0=str(y0), x1=str(x1),
                y1=str(y1))))
        x = x1 + 1
    return rules, len(rules)


def _prop_symmetry_multi_candidate(
        rng: random.Random, width: int, height: int,
        colors: Sequence[str], symbols: Sequence[str],
        tiling_period: Optional[int] = None
        ) -> Optional[Tuple[Drawing, List[Rule], Dict[str, int]]]:
    """One multi-content symmetry candidate. With
    ``tiling_period`` set this is the combined symmetry+tiling
    family (period 4: checkerboard period 2 divides it, so
    filled shifted pairs carry the same token)."""
    tokens = _prop_multi_tokens(rng, colors, symbols)
    if tokens is None:
        return None
    axes = []
    if width % 2 == 1:
        axes.append("vertical")
    if height % 2 == 1:
        axes.append("horizontal")
    if not axes:
        # Checkerboard is mirror-invariant only across an odd
        # dimension; even x even cannot host this family.
        return None
    axis = rng.choice(axes)

    def mirror(cell: Tuple[int, int]) -> Tuple[int, int]:
        x, y = cell
        return (width - 1 - x, y) if axis == "vertical" \
            else (x, height - 1 - y)

    # Mirrored exclusion rects, each strictly on one side of the
    # axis (the mirror is forced empty by the symmetry rule, so
    # only the rect itself needs an exclusion rule).
    n_rect = rng.randint(2, 4)
    rects: List[Tuple[int, int, int, int]] = []
    excluded: set = set()
    for _ in range(60):
        if len(rects) >= n_rect:
            break
        if axis == "vertical":
            half = (width - 1) // 2
            if half < 1:
                break
            x0 = rng.randrange(half)
            x1 = min(half - 1, x0 + rng.randint(0, 2))
            y0 = rng.randrange(height)
            y1 = min(height - 1, y0 + rng.randint(0, 2))
        else:
            half = (height - 1) // 2
            if half < 1:
                break
            y0 = rng.randrange(half)
            y1 = min(half - 1, y0 + rng.randint(0, 2))
            x0 = rng.randrange(width)
            x1 = min(width - 1, x0 + rng.randint(0, 2))
        cells = {(x, y) for y in range(y0, y1 + 1)
                 for x in range(x0, x1 + 1)}
        cells |= {mirror(c) for c in cells}
        if len(excluded | cells) > (width * height) // 4:
            continue
        if cells & excluded:
            continue
        rects.append((x0, y0, x1, y1))
        excluded |= cells
    if not rects:
        return None
    filled = {(x, y) for y in range(height) for x in range(width)
              if (x, y) not in excluded}
    # Parity-balance by excluding mirrored majority pairs (diff
    # moves by 2; one exclusion per pair, symmetry forces the
    # mirror) and at most one centre-axis cell (diff moves by 1).
    balance_rects: List[Tuple[int, int, int, int]] = []
    for _guard in range(width * height):
        diff = _parity_diff(filled)
        if diff == 0:
            break
        parity = 0 if diff > 0 else 1
        removed = False
        if abs(diff) >= 2:
            cands = [c for c in filled
                     if (c[0] + c[1]) % 2 == parity
                     and mirror(c) != c and mirror(c) in filled
                     and c < mirror(c)]
            rng.shuffle(cands)
            for c in cands[:40]:
                new_filled = filled - {c, mirror(c)}
                if _prop_connected(new_filled):
                    filled = new_filled
                    balance_rects.append((c[0], c[1], c[0], c[1]))
                    removed = True
                    break
        else:
            cands = [c for c in filled
                     if (c[0] + c[1]) % 2 == parity
                     and mirror(c) == c]
            rng.shuffle(cands)
            for c in cands[:40]:
                new_filled = filled - {c}
                if _prop_connected(new_filled):
                    filled = new_filled
                    balance_rects.append((c[0], c[1], c[0], c[1]))
                    removed = True
                    break
        if not removed:
            return None
    total = len(filled)
    if _parity_diff(filled) != 0 or total < MIN_FILLED_CELLS \
            or not _prop_connected(filled):
        return None
    ideal = _prop_checkerboard_ideal(width, height, filled, tokens)
    if axis == "vertical":
        side = sorted(c for c in filled if 2 * c[0] < width - 1)
    else:
        side = sorted(c for c in filled if 2 * c[1] < height - 1)
    if len(side) < 3:
        side = sorted(filled)
    seed_cells = rng.sample(side, min(3, len(side)))
    rules: List[Rule] = [
        Rule("symmetry", rule_params("symmetry", axis=axis)),
    ]
    if tiling_period is not None:
        rules.append(Rule("tiling", rule_params(
            "tiling", period_x=str(tiling_period),
            period_y=str(tiling_period))))
    rules.extend(_prop_multi_content_rules(tokens, total))
    rules.extend(_prop_position_rules(ideal, seed_cells))
    for (x0, y0, x1, y1) in rects + balance_rects:
        rules.append(Rule("exclusion", rule_params(
            "exclusion", x0=str(x0), y0=str(y0), x1=str(x1),
            y1=str(y1))))
    meta = {"balance_exclusions": len(balance_rects),
            "exclusion_rects": len(rects) + len(balance_rects)}
    return ideal, rules, meta


def _prop_tiling_multi_candidate(
        rng: random.Random, width: int, height: int,
        colors: Sequence[str], symbols: Sequence[str]
        ) -> Optional[Tuple[Drawing, List[Rule], Dict[str, int]]]:
    """One multi-content tiling candidate: periodic stripes with
    an EVEN period and even filled width, checkerboard fill."""
    tokens = _prop_multi_tokens(rng, colors, symbols)
    if tokens is None:
        return None
    vertical = rng.random() < 0.5
    span = width if vertical else height
    periods = [p for p in (4, 6) if p < span]
    if not periods:
        return None
    period = rng.choice(periods)
    filled_width = rng.choice(
        [w for w in (2, 4) if w < period])
    if vertical:
        filled = {(x, y) for y in range(height) for x in range(width)
                  if x % period < filled_width}
        shift_offsets = [(period, 0), (-period, 0),
                         (period, 1), (-period, -1),
                         (period, -1), (-period, 1)]
    else:
        filled = {(x, y) for y in range(height) for x in range(width)
                  if y % period < filled_width}
        shift_offsets = [(0, period), (0, -period),
                         (1, period), (-1, -period),
                         (-1, period), (1, -period)]
    # Parity-balance by excluding spread-out majority-parity
    # single cells inside the filled stripes, keeping the
    # adjacency+tiling-shift cascade graph connected. (Even
    # period + even filled width keeps |diff| tiny; the loop is
    # generic anyway and fails the attempt if it cannot balance.)
    holes: set = set()
    for _guard in range(width * height):
        diff = _parity_diff(filled)
        if diff == 0:
            break
        parity = 0 if diff > 0 else 1
        cands = [c for c in filled
                 if (c[0] + c[1]) % 2 == parity
                 and all((c[0] + dx, c[1] + dy) not in holes
                         for dx, dy in ((1, 0), (-1, 0),
                                        (0, 1), (0, -1)))]
        rng.shuffle(cands)
        removed = False
        for c in cands[:40]:
            new_filled = filled - {c}
            if _prop_cascade_connected(new_filled, shift_offsets):
                filled = new_filled
                holes.add(c)
                removed = True
                break
        if not removed:
            return None
    total = len(filled)
    if _parity_diff(filled) != 0 or total < MIN_FILLED_CELLS \
            or total >= width * height \
            or not _prop_cascade_connected(filled, shift_offsets):
        return None
    ideal = _prop_checkerboard_ideal(width, height, filled, tokens)
    if vertical:
        seed_cells = [(0, 0), (0, height // 2), (0, height - 1)]
    else:
        seed_cells = [(0, 0), (width // 2, 0), (width - 1, 0)]
    seed_cells = [c for c in seed_cells if c in filled]
    if len(seed_cells) < 3:
        seed_cells = rng.sample(sorted(filled), 3)
    rules: List[Rule] = []
    # Both periods must be EVEN: the tiling checker pairs
    # (px,0), (0,py) and (px,py) shifts, and an odd shift flips
    # the checkerboard token. The stripe axis gets the stripe
    # period; the cross axis gets the checkerboard period 2.
    if vertical:
        rules.append(Rule("tiling", rule_params(
            "tiling", period_x=str(period), period_y="2")))
    else:
        rules.append(Rule("tiling", rule_params(
            "tiling", period_x="2", period_y=str(period))))
    rules.extend(_prop_multi_content_rules(tokens, total))
    rules.extend(_prop_position_rules(ideal, seed_cells))
    # One exclusion rectangle per empty stripe, plus the
    # parity-balancing single-cell holes.
    if vertical:
        x = filled_width
        while x < width:
            x1 = min(width - 1, x + (period - filled_width) - 1)
            rules.append(Rule("exclusion", rule_params(
                "exclusion", x0=str(x), y0="0", x1=str(x1),
                y1=str(height - 1))))
            x += period
    else:
        y = filled_width
        while y < height:
            y1 = min(height - 1, y + (period - filled_width) - 1)
            rules.append(Rule("exclusion", rule_params(
                "exclusion", x0="0", y0=str(y), x1=str(width - 1),
                y1=str(y1))))
            y += period
    for (x, y) in sorted(holes):
        rules.append(Rule("exclusion", rule_params(
            "exclusion", x0=str(x), y0=str(y), x1=str(x),
            y1=str(y))))
    meta = {"balance_exclusions": len(holes), "period": period,
            "filled_width": filled_width}
    return ideal, rules, meta


def _prop_pyramid_multi_candidate(
        rng: random.Random, width: int, height: int,
        colors: Sequence[str], symbols: Sequence[str]
        ) -> Optional[Tuple[Drawing, List[Rule], Dict[str, int]]]:
    """One multi-content pyramid candidate: even-rows pyramid
    plus the parity-balancing teeth row below its base (see the
    section comment; a plain pyramid's parity diff is ``rows``,
    never 0)."""
    tokens = _prop_multi_tokens(rng, colors, symbols)
    if tokens is None:
        return None
    max_rows = min(height - 1, (width + 1) // 2)
    row_choices = [r for r in range(4, max_rows + 1) if r % 2 == 0]
    if not row_choices:
        return None
    rows = rng.choice(row_choices)
    if width - rows < rows - 1:
        return None
    apex_x = rng.randrange(rows - 1, width - rows + 1)
    apex_y = rng.randrange(height - rows)
    cells = [(x, y) for (x, y) in _pyramid_cells(apex_x, apex_y, rows)
             if 0 <= x < width and 0 <= y < height]
    if len(cells) != rows * rows:
        return None
    apex_parity = (apex_x + apex_y) % 2
    teeth_y = apex_y + rows
    teeth = [(x, teeth_y)
             for x in range(apex_x - rows + 1, apex_x + rows)
             if (x + teeth_y) % 2 != apex_parity]
    filled = set(cells) | set(teeth)
    total = len(filled)
    # By construction: len(teeth) == rows minority-parity cells,
    # so the parity counts are exactly equal. Verified, not
    # assumed -- a mismatch fails the attempt.
    if len(teeth) != rows or _parity_diff(filled) != 0 \
            or total < MIN_FILLED_CELLS \
            or not _prop_connected(filled):
        return None
    ideal = _prop_checkerboard_ideal(width, height, filled, tokens)
    rules: List[Rule] = [
        Rule("construction", rule_params(
            "construction", shape="pyramid", apex_x=str(apex_x),
            apex_y=str(apex_y), rows=str(rows))),
    ]
    rules.extend(_prop_multi_content_rules(tokens, total))
    seed_cells = [(apex_x, apex_y),
                  (apex_x - rows + 1, apex_y + rows - 1),
                  (apex_x + rows - 1, apex_y + rows - 1)]
    seed_cells = [c for c in seed_cells if c in filled]
    rules.extend(_prop_position_rules(ideal, seed_cells))
    cover, n_rects = _prop_exclusion_cover_rules(filled, width, height)
    rules.extend(cover)
    meta = {"rows": rows, "teeth": len(teeth),
            "exclusion_rects": n_rects}
    return ideal, rules, meta


def _prop_symmetry_irregular_candidate(
        rng: random.Random, width: int, height: int,
        colors: Sequence[str], symbols: Sequence[str],
        deviations: int
        ) -> Optional[Tuple[Drawing, List[Rule], Dict[str, int]]]:
    """One combined symmetry+irregular candidate: mirror-
    symmetric random-walk skyline (odd width), parity-balanced
    deviations in mirrored pairs, checkerboard multi fill."""
    tokens = _prop_multi_tokens(rng, colors, symbols)
    if tokens is None or width < 5 or width % 2 == 0 or height < 4:
        return None
    center = width // 2
    lo = max(2, height // 4)
    hi = max(lo + 1, (3 * height) // 4)
    step = max(2, height // 5)
    heights = [0] * width
    cur = rng.randint(lo, hi)
    for x in range(center + 1):
        heights[x] = cur
        heights[width - 1 - x] = cur
        cur = max(lo, min(hi, cur + rng.randint(-step, step)))
    if len(set(heights)) < 3:
        return None

    def filled_of(hs: Sequence[int]) -> set:
        return {(x, y) for x in range(width)
                for y in range(height - hs[x], height)}

    # Balance parity by +-1 height tweaks: a mirrored pair moves
    # the diff by 2 (mirror cells share parity at odd width),
    # the centre column moves it by 1.
    filled = filled_of(heights)
    for _guard in range(4 * width + 40):
        diff = _parity_diff(filled)
        if diff == 0:
            break
        xs = list(range(center + 1))
        rng.shuffle(xs)
        done = False
        for x in xs:
            move = 1 if x == center else 2
            if abs(diff) < move:
                continue
            top = height - heights[x]
            s_top = 1 if (x + top) % 2 == 0 else -1
            if heights[x] > 2 and ((diff > 0 and s_top > 0)
                                   or (diff < 0 and s_top < 0)):
                heights[x] -= 1
                heights[width - 1 - x] -= 1
                done = True
                break
        if not done:
            for x in xs:
                move = 1 if x == center else 2
                if abs(diff) < move:
                    continue
                top = height - heights[x]
                if top >= 1:
                    s_new = 1 if (x + top - 1) % 2 == 0 else -1
                    if (diff > 0 and s_new < 0) \
                            or (diff < 0 and s_new > 0):
                        heights[x] += 1
                        heights[width - 1 - x] += 1
                        done = True
                        break
        if not done:
            return None
        filled = filled_of(heights)
    if _parity_diff(filled) != 0 or len(filled) < MIN_FILLED_CELLS:
        return None

    holes: set = set()
    prots: set = set()

    def mirror(cell: Tuple[int, int]) -> Tuple[int, int]:
        return (width - 1 - cell[0], cell[1])

    def find_hole_pair(parity: int, exclude: set):
        cands = []
        for c in filled - holes:
            if c[0] >= center or (c[0] + c[1]) % 2 != parity:
                continue
            m = mirror(c)
            if c in exclude or m in exclude or m not in filled:
                continue
            if all(sum(nb in filled for nb in
                       ((cell[0] + 1, cell[1]), (cell[0] - 1, cell[1]),
                        (cell[0], cell[1] + 1),
                        (cell[0], cell[1] - 1))) >= 3
                   for cell in (c, m)):
                cands.append((c, m))
        return rng.choice(cands) if cands else None

    def find_prot_pair(parity: int, exclude: set):
        tops: Dict[int, int] = {}
        for (x, y) in filled:
            if x not in tops or y < tops[x]:
                tops[x] = y
        cands = []
        for x in range(center):
            if x not in tops:
                continue
            c = (x, tops[x] - 1)
            m = mirror(c)
            if c[1] >= 0 and c not in filled and m not in filled \
                    and c not in exclude and m not in exclude \
                    and (c[0] + c[1]) % 2 == parity:
                cands.append((c, m))
        return rng.choice(cands) if cands else None

    # Deviations in groups of four cells (two mirrored pairs)
    # whose parity effects cancel exactly.
    n_groups = (int(deviations) + 3) // 4 if deviations > 0 else 0
    for _group in range(n_groups):
        applied = False
        for _try in range(200):
            kind = rng.choice(["hole+prot", "hole+hole", "prot+prot"])
            p = rng.randint(0, 1)
            if kind == "hole+prot":
                pairs = [("hole", find_hole_pair(p, set())),
                         ("prot", find_prot_pair(p, set()))]
            elif kind == "hole+hole":
                first = find_hole_pair(p, set())
                excl = set(first) if first else set()
                pairs = [("hole", first),
                         ("hole", find_hole_pair(1 - p, excl))]
            else:
                first = find_prot_pair(p, set())
                excl = set(first) if first else set()
                pairs = [("prot", first),
                         ("prot", find_prot_pair(1 - p, excl))]
            if any(pair is None for _t, pair in pairs):
                continue
            new_filled = set(filled)
            for typ, pair in pairs:
                for c in pair:  # type: ignore[union-attr]
                    if typ == "hole":
                        new_filled.discard(c)
                    else:
                        new_filled.add(c)
            if len(new_filled) < MIN_FILLED_CELLS \
                    or not _prop_connected(new_filled):
                continue
            for typ, pair in pairs:
                (holes if typ == "hole" else prots).update(pair)  # type: ignore[arg-type]
            filled = new_filled
            applied = True
            break
        if not applied:
            return None
    if _parity_diff(filled) != 0 or not _prop_connected(filled):
        return None
    total = len(filled)
    ideal = _prop_checkerboard_ideal(width, height, filled, tokens)
    rules: List[Rule] = [
        Rule("symmetry", rule_params("symmetry", axis="vertical")),
    ]
    rules.extend(_prop_multi_content_rules(tokens, total))
    cover, n_rects = _prop_exclusion_cover_rules(filled, width, height)
    rules.extend(cover)
    rules.extend(_prop_position_rules(
        ideal, rng.sample(sorted(filled), 3)))
    meta = {
        "deviations_applied": len(holes) + len(prots),
        "holes": len(holes),
        "protrusions": len(prots),
        "exclusion_rects": n_rects,
        "distinct_heights": len(set(heights)),
    }
    return ideal, rules, meta


_PROP_BUILDERS = {
    "symmetry": _prop_symmetry_candidate,
    "tiling": _prop_tiling_candidate,
    "pyramid": _prop_pyramid_candidate,
}

_PROP_MULTI_BUILDERS = {
    "symmetry": _prop_symmetry_multi_candidate,
    "tiling": _prop_tiling_multi_candidate,
    "pyramid": _prop_pyramid_multi_candidate,
}


def generate_propagation_task(
    seed: Optional[int] = None,
    width: Optional[int] = None,
    height: Optional[int] = None,
    family: Optional[str] = None,
    colors: Optional[Sequence[str]] = None,
    symbols: Optional[Sequence[str]] = None,
    max_attempts: int = _PROPAGATION_MAX_ATTEMPTS,
    deviations: Optional[int] = None,
    content: Optional[str] = None,
) -> Optional[Task]:
    """Generate one propagation-unique task at ANY size.

    Builds candidates (symmetry / tiling by default; ``family``
    fixes one of "symmetry", "tiling", "pyramid", "irregular",
    "symmetry_tiling", "symmetry_irregular"), witness-first,
    and proves each with the deterministic forced propagator
    (``engine.propagate.prove_unique``). On "proven" the task
    is returned as CONFIRMED (unique=True,
    method="propagation", with the certificate summary in
    ``uniqueness_detail``); on "stalled" / "contradiction" the
    attempt is discarded and retried with fresh randomness
    (bounded by ``max_attempts``). If all attempts fail, None
    is returned -- a non-unique task is NEVER issued from this
    path. Every task from the default path carries a symmetry
    or tiling rule, and none is an irregular shape. The
    explicit "irregular" family is bounded-irregularity
    (random-walk skyline + ``deviations`` parity-balanced
    holes/protrusions, applied in pairs; default
    ``2 * max(1, min(width, height) // 10)``); extreme random
    blobs stay outside this path (M20/M24 boundary -- see the
    section comment above). ``deviations`` is only meaningful
    for family="irregular" and family="symmetry_irregular";
    passing it for another family (or the default rotation)
    raises ValueError rather than being silently ignored.

    ``content`` selects the fill: "single" (the default
    behaviour -- one colour, one symbol; existing seeds
    reproduce exactly) or "multi" (correlated checkerboard,
    >=2 colours AND >=2 symbols; symmetry/tiling/pyramid and
    the default rotation). The combined families
    "symmetry_tiling" / "symmetry_irregular" are explicit-only
    (never in the default rotation) and always multi: passing
    content="single" for them raises ValueError, as does
    content="multi" for family="irregular" (that family is
    two-colour/one-symbol by design). Multi symmetry needs an
    odd dimension (even x even returns None); see the section
    comment for the other multi limits.

    The returned task is an ordinary Task: its canonical
    description and full-precision prompt are filled in by the
    text engine, it passes the feasibility gate with its own
    drawing as witness and the never-asks-without-ideal gate
    before it is issued, and the text pipeline (prompt, READ,
    verification, scoring) works on it exactly as on any other
    task. ``position_rule_fraction`` is the measured pinning
    ratio (positions stay a minority); ``global_only_unique``
    is computed by re-running the proof with the position
    rules removed. A fixed ``seed`` reproduces the same task.
    """
    rng, effective_seed = _rng_for(seed)
    if family is not None and family not in _PROPAGATION_FAMILIES:
        raise ValueError(f"unknown propagation family {family!r}")
    if content is not None and content not in ("single", "multi"):
        raise ValueError(f"unknown content {content!r}")
    if family in _PROP_COMBINED_FAMILIES and content == "single":
        raise ValueError(
            f"family={family!r} is always multi content; "
            "content='single' cannot be honoured")
    if family == "irregular" and content == "multi":
        raise ValueError(
            "family='irregular' is two-colour/one-symbol by "
            "design; content='multi' is not defined for it")
    eff_content = ("multi" if family in _PROP_COMBINED_FAMILIES
                   or content == "multi" else "single")
    if deviations is not None and family not in (
            "irregular", "symmetry_irregular"):
        raise ValueError(
            "deviations is only meaningful for "
            "family='irregular'/'symmetry_irregular', "
            f"got family={family!r}")
    if deviations is not None and int(deviations) < 0:
        raise ValueError(f"deviations must be >= 0, got {deviations!r}")
    w = int(width) if width is not None else 13
    h = int(height) if height is not None else 13
    if w <= 0 or h <= 0:
        raise ValueError(f"grid size must be positive, got {w}x{h}")
    if w * h < MIN_FILLED_CELLS:
        raise ValueError(
            f"a {w}x{h} grid cannot hold the minimum "
            f"{MIN_FILLED_CELLS} filled cells")
    palette_colors = list(colors) if colors else list(_DEFAULT_COLORS)
    palette_symbols = list(symbols) if symbols else list(_DEFAULT_SYMBOLS)
    families = [family] if family is not None else ["symmetry", "tiling"]
    eff_deviations = (int(deviations) if deviations is not None
                      else 2 * max(1, min(w, h) // 10))
    for _attempt in range(max_attempts):
        fam = rng.choice(families)
        meta: Dict[str, int] = {}
        if fam == "irregular":
            candidate = _prop_irregular_candidate(
                rng, w, h, palette_colors, palette_symbols,
                eff_deviations)
            if candidate is None:
                continue
            ideal, rules, meta = candidate
        elif fam == "symmetry_irregular":
            candidate = _prop_symmetry_irregular_candidate(
                rng, w, h, palette_colors, palette_symbols,
                eff_deviations)
            if candidate is None:
                continue
            ideal, rules, meta = candidate
        elif fam == "symmetry_tiling":
            candidate = _prop_symmetry_multi_candidate(
                rng, w, h, palette_colors, palette_symbols,
                tiling_period=4)
            if candidate is None:
                continue
            ideal, rules, meta = candidate
        elif eff_content == "multi":
            candidate = _PROP_MULTI_BUILDERS[fam](
                rng, w, h, palette_colors, palette_symbols)
            if candidate is None:
                continue
            ideal, rules, meta = candidate
        else:
            builder = _PROP_BUILDERS[fam]
            candidate = builder(rng, w, h, palette_colors, palette_symbols)
            if candidate is None:
                continue
            ideal, rules = candidate
        try:
            validate_rule_set(rules, w, h, palette_symbols,
                              palette_colors, witness=ideal)
        except Exception:
            continue
        t0 = time.monotonic()
        result = prove_unique(rules, ideal, w, h, palette_colors,
                              palette_symbols)
        elapsed = time.monotonic() - t0
        if result.status != "proven":
            continue
        # Pinning proof: does the task stay unique with every
        # position rule removed?
        global_rules = [r for r in rules if r.kind != "position"]
        if global_rules and len(global_rules) < len(rules):
            sub = prove_unique(global_rules, ideal, w, h,
                               palette_colors, palette_symbols)
            global_only = sub.status == "proven"
        elif not global_rules:
            global_only = False
        else:
            global_only = True
        from .uniqueness import position_rule_fraction as _prf
        frac = _prf(rules)
        if frac >= 0.5:
            continue
        shape_kind = ("pyramid" if fam == "pyramid"
                      else "irregular" if fam in (
                          "irregular", "symmetry_irregular")
                      else "rectangle_solid")
        if fam == "irregular":
            detail_suffix = (
                f"; family=irregular bounded-irregularity skyline, "
                f"deviations_applied={meta.get('deviations_applied')} "
                f"(holes={meta.get('holes')}, "
                f"protrusions={meta.get('protrusions')}), "
                f"exclusion_rects={meta.get('exclusion_rects')}, "
                f"distinct_heights={meta.get('distinct_heights')}")
        elif eff_content == "multi":
            meta_text = ", ".join(
                f"{key}={meta[key]}" for key in sorted(meta))
            detail_suffix = (
                f"; family={fam} content=multi correlated "
                f"checkerboard (>=2 colours, >=2 symbols)"
                + (f", {meta_text}" if meta_text else ""))
        else:
            detail_suffix = ""
        task = Task(
            task_id=(f"PROP{effective_seed:08x}-{fam}-{w}x{h}"
                     + ("-multi" if eff_content == "multi" else "")),
            seed=effective_seed,
            width=w,
            height=h,
            shape_kind=shape_kind,
            symbol_mode="constrained",
            allowed_symbols=tuple(palette_symbols),
            allowed_colors=tuple(palette_colors),
            rules=tuple(rules),
            ideal=ideal,
            unique=True,
            uniqueness_method="propagation",
            uniqueness_detail=(
                f"confirmed: exactly one satisfying drawing, proven "
                f"by deterministic forced propagation in "
                f"{result.n_steps} steps, {elapsed:.2f}s; "
                f"ideal proven correct by the feasibility gate + "
                f"same-checker verification + "
                f"never-asks-without-ideal gate{detail_suffix}"),
            position_rule_fraction=frac,
            global_only_unique=global_only,
        )
        from .textgen import describe, prompt
        from .verify import validate_task_complete

        task.description = describe(task)
        task.prompt = prompt(task)
        try:
            validate_task_complete(task)
        except Exception:
            continue
        return task
    return None


def generate_tasks(n: int, seed: Optional[int] = None, **kwargs) -> List[Task]:
    """Generate ``n`` fresh tasks. With ``seed=None`` every task
    gets its own fresh random seed; with an explicit seed the
    sequence is reproducible."""
    if n < 0:
        raise ValueError(f"cannot generate {n} tasks")
    out: List[Task] = []
    if seed is None:
        for _ in range(n):
            out.append(generate_full_task(seed=None, **kwargs))
    else:
        rng = random.Random(int(seed))
        for _ in range(n):
            out.append(generate_full_task(seed=rng.randrange(2 ** 31), **kwargs))
    return out


def generate_from_description(text: str) -> Task:
    """Rebuild a task from its canonical description (text
    engine). The rebuilt task's ideal drawing is the drawing the
    description describes. See ``engine/textgen.py``."""
    from .textgen import parse_description

    return parse_description(text)


def round_trip_self_check(n: int = 50, seed: Optional[int] = None,
                          **kwargs) -> Dict[str, object]:
    """Generate ``n`` tasks and check the round-trip identities
    on each one: describing a generated task and parsing the
    description back gives the same task, and describing the
    parsed task gives the same text. Returns a report dict with
    ``checked`` and ``mismatches`` (which must be 0) plus a
    ``details`` list of any mismatching task ids."""
    from .textgen import check_round_trip

    tasks = generate_tasks(n, seed=seed, **kwargs)
    return check_round_trip(tasks)


if __name__ == "__main__":
    report = round_trip_self_check(n=50)
    print(report)
