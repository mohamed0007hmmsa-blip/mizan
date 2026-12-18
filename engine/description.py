"""Taught relative description format for READ tasks.

Mohamed's design (2026-12-18): before the test the model is
TAUGHT the relative format explicitly, with a worked example,
and told plainly to find the SHORTEST description in this
format that the engine understands and that regenerates exactly
the drawing. Intelligence then shows as rule-following +
economy, not as guessing an unstated canonical spelling.

Format (operations apply in order; END terminates):

    SIZE w h
    FILL color symbol        (or FILL . for empty base)
    ROW yspec: run; run      yspec: y | y-y | y,y,...
                             run: xspec color symbol
                                | xspec symbol
                                | xspec .
                                | xspec alt color,color symbol
                             xspec: x | x-x | x,x-x,...
    RECT x0-x1 y0-y1 color symbol   (or RECT ... .)
    PARITY even=color odd=color symbol
    MIRROR vertical|horizontal|both
    TILE px py
    END

PARITY recolours every filled cell by (x+y) parity and sets the
symbol. MIRROR reflects the current drawing onto itself (union).
TILE repeats the current top-left px-by-py tile over the grid.

Semantic acceptance: any description in this format (or the old
canonical language) that deterministically regenerates exactly
the ideal drawing is CORRECT, whatever its wording. Economy is
reported separately: min(1, canonical_length / model_length),
where canonical_length is the shortest description the engine
itself can construct from its compression strategies (grouped
rows, fill+deviations, occupancy+parity, mirror domain, tile).
That is a relative reference, NOT a proven absolute minimum:
general shortest description is uncomputable, and no such claim
is made anywhere. For restricted families, counting lower
bounds are proven in lean/DescriptionEconomy.lean.

Legacy tolerance (for re-scoring stored replies): SHAPE/MODE/
SYMBOLS/COLORS/UNIQUE headers are accepted and ignored;
``RULE checkerboard ...`` / ``RULE color parity ...`` lines are
read as PARITY; a lone ``RULE count target=color value=C n=N``
plus only empty marks fills the rest when the count forces it.
A description that does not determine the drawing (e.g. a
skyline named without its profile) regenerates nothing and
scores incorrect -- incomplete is incomplete, format or not.
"""

from __future__ import annotations

import re
from collections import Counter
from typing import Dict, List, Optional, Tuple

from .blocks import COLORS, Block, Drawing

__all__ = [
    "READ_TAUGHT_EXAMPLE",
    "READ_FORMAT_RULES",
    "regenerate_drawing",
    "canonical_description",
    "canonical_length",
]

Cell = Optional[Tuple[str, str]]  # (color, symbol) or None

READ_FORMAT_RULES = (
    "Description format (the engine understands exactly this):\n"
    "SIZE w h\n"
    "FILL color symbol   -- optional base filling every cell (FILL . = empty base)\n"
    "ROW yspec: run; run -- yspec is y, y-y, or y,y,...; a run is\n"
    "    xspec color symbol, xspec symbol, xspec . (empty), or\n"
    "    xspec alt color,color symbol (colours alternate by x);\n"
    "    xspec is x, x-x, or x,x-x,...\n"
    "RECT x0-x1 y0-y1 color symbol   -- or RECT x0-x1 y0-y1 .\n"
    "PARITY even=color odd=color symbol -- recolour filled cells by (x+y) parity\n"
    "MIRROR vertical|horizontal|both -- reflect the drawing onto itself\n"
    "TILE px py -- repeat the top-left px by py tile over the whole grid\n"
    "END\n"
    "Lines apply in order. Find the SHORTEST description in this "
    "format that regenerates exactly this drawing. A shorter "
    "correct description scores higher economy; any description "
    "that regenerates the drawing exactly is correct."
)

READ_TAUGHT_EXAMPLE = (
    "EXAMPLE (a different, tiny drawing -- format only):\n"
    "drawing rows: red=* red=* . / . red=* . / red=* red=* .\n"
    "shortest description:\n"
    "SIZE 3 3\n"
    "ROW 0,2: 0-1 red *\n"
    "ROW 1: 1 red *\n"
    "END"
)


def _parse_spec(spec: str) -> List[int]:
    out: List[int] = []
    for part in spec.split(","):
        part = part.strip()
        m = re.fullmatch(r"(\d+)(?:-(\d+))?", part)
        if m is None:
            raise ValueError(f"bad index spec {spec!r}")
        a = int(m.group(1))
        b = int(m.group(2)) if m.group(2) is not None else a
        if b < a:
            raise ValueError(f"bad index range {part!r}")
        out.extend(range(a, b + 1))
    return out


def _spec_text(idxs: List[int]) -> str:
    """Compact index spec: merge consecutive runs."""
    if not idxs:
        return ""
    parts = []
    start = prev = idxs[0]
    for v in idxs[1:]:
        if v == prev + 1:
            prev = v
        else:
            parts.append(f"{start}" if start == prev else f"{start}-{prev}")
            start = prev = v
    parts.append(f"{start}" if start == prev else f"{start}-{prev}")
    return ",".join(parts)


def regenerate_drawing(text: str) -> Drawing:
    """Parse a taught-format (or legacy-tolerated) description and
    regenerate the drawing it determines. Raises ValueError if
    the text does not determine a drawing."""
    if not isinstance(text, str) or not text.strip():
        raise ValueError("description must be non-empty text")
    lines = [ln.strip() for ln in text.strip().splitlines() if ln.strip()]
    if lines and lines[-1] == "END":
        lines = lines[:-1]
    width = height = None
    grid: List[List[Cell]] = []
    colors_hint: List[str] = []
    symbols_hint: List[str] = []
    parity: Optional[Tuple[str, str, Optional[str]]] = None
    count_rule: Optional[Tuple[str, int]] = None
    saw_occupancy = False
    empty_marks = set()

    def ensure_grid():
        if width is None:
            raise ValueError("SIZE line must come first")

    for ln in lines:
        if ln.startswith(("TASK ", "SEED ", "SHAPE ", "MODE ", "UNIQUE ")):
            continue
        if ln.startswith("SYMBOLS "):
            symbols_hint = [s for s in ln[8:].split(",") if s]
            continue
        if ln.startswith("COLORS "):
            colors_hint = [s for s in ln[7:].split(",") if s]
            continue
        if ln.startswith("SIZE "):
            parts = ln.split()
            if len(parts) != 3:
                raise ValueError(f"bad SIZE line {ln!r}")
            width, height = int(parts[1]), int(parts[2])
            if width <= 0 or height <= 0:
                raise ValueError("SIZE must be positive")
            grid = [[None] * width for _ in range(height)]
            continue
        ensure_grid()
        if ln.startswith("FILL "):
            rest = ln[5:].split()
            if rest == ["."]:
                grid = [[None] * width for _ in range(height)]
            elif len(rest) == 2:
                grid = [[(rest[0], rest[1])] * width for _ in range(height)]
            else:
                raise ValueError(f"bad FILL line {ln!r}")
            saw_occupancy = True
            continue
        if ln.startswith("ROW "):
            m = re.fullmatch(r"ROW ([\d,\-]+): (.+)", ln)
            if m is None:
                raise ValueError(f"bad ROW line {ln!r}")
            ys = _parse_spec(m.group(1))
            _run_re = re.compile(
                r"\d[\d,\-]* (?:alt \w+,\w+ \S(?=[\s,;|]|$)|alternating \w+,\w+ \S(?=[\s,;|]|$)"
                r"|\w+ \S(?=[\s,;|]|$)|\S(?=[\s,;|]|$))")
            _runs = _run_re.findall(m.group(2))
            if not _runs:
                raise ValueError(f"bad ROW line {ln!r}")
            for run in _runs:
                run = run.strip()
                if not run:
                    continue
                toks = run.split()
                xs = _parse_spec(toks[0])
                rest = toks[1:]
                for y in ys:
                    if not (0 <= y < height):
                        raise ValueError(f"ROW y={y} outside grid")
                    for x in xs:
                        if not (0 <= x < width):
                            raise ValueError(f"run x={x} outside grid")
                        if rest == ["."]:
                            grid[y][x] = None
                            empty_marks.add((x, y))
                        elif len(rest) == 3 and rest[0] == "alt":
                            c1, c2 = rest[1].split(",")
                            color = c1 if (x - xs[0]) % 2 == 0 else c2
                            grid[y][x] = (color, rest[2])
                        elif len(rest) == 2 and rest[0] in COLORS:
                            grid[y][x] = (rest[0], rest[1])
                        elif len(rest) == 1:
                            # symbol only; colour from PARITY or hint
                            color = colors_hint[0] if len(colors_hint) == 1 else "?"
                            grid[y][x] = (color, rest[0])
                        elif len(rest) == 2 and rest[0] == "alternating":
                            raise ValueError(f"bad run {run!r}")
                        else:
                            # legacy: "8-10 alternating red,yellow -"
                            mm = re.fullmatch(
                                r"alternating ([\w]+),([\w]+) (\S+)",
                                " ".join(rest))
                            if mm is None:
                                raise ValueError(f"bad run {run!r}")
                            c1, c2, sym = mm.groups()
                            color = c1 if (x - xs[0]) % 2 == 0 else c2
                            grid[y][x] = (color, sym)
                saw_occupancy = True
            continue
        if ln.startswith("RECT "):
            toks = ln.split()
            if len(toks) not in (4, 5):
                raise ValueError(f"bad RECT line {ln!r}")
            xs = _parse_spec(toks[1]); ys = _parse_spec(toks[2])
            cell: Cell = None if toks[3:] == ["."] else (toks[3], toks[4])
            for y in ys:
                for x in xs:
                    if not (0 <= x < width and 0 <= y < height):
                        raise ValueError("RECT outside grid")
                    grid[y][x] = cell
            saw_occupancy = True
            continue
        if ln.startswith("PARITY "):
            m = re.fullmatch(
                r"PARITY even=(\w+) odd=(\w+)(?: (\S+))?", ln)
            if m is None:
                raise ValueError(f"bad PARITY line {ln!r}")
            parity = (m.group(1), m.group(2), m.group(3))
            continue
        if ln.startswith("MIRROR "):
            axis = ln[7:].strip()
            if axis not in ("vertical", "horizontal", "both"):
                raise ValueError(f"bad MIRROR line {ln!r}")
            src = [row[:] for row in grid]
            for y in range(height):
                for x in range(width):
                    if src[y][x] is None:
                        continue
                    if axis in ("vertical", "both"):
                        grid[y][width - 1 - x] = src[y][x]
                    if axis in ("horizontal", "both"):
                        grid[height - 1 - y][x] = src[y][x]
                    if axis == "both":
                        grid[height - 1 - y][width - 1 - x] = src[y][x]
            saw_occupancy = True
            continue
        if ln.startswith("TILE "):
            toks = ln.split()
            if len(toks) != 3:
                raise ValueError(f"bad TILE line {ln!r}")
            px, py = int(toks[1]), int(toks[2])
            if px <= 0 or py <= 0:
                raise ValueError("TILE periods must be positive")
            tile = [[grid[y][x] for x in range(min(px, width))]
                    for y in range(min(py, height))]
            for y in range(height):
                for x in range(width):
                    grid[y][x] = tile[y % py][x % px]
            saw_occupancy = True
            continue
        if ln.startswith("RULE "):
            low = ln.lower()
            if "checkerboard" in low or "parity" in low:
                # legacy parity spellings, e.g.
                # RULE checkerboard even=yellow odd=red
                # RULE color parity row+col odd=yellow even=blue
                # RULE checkerboard red=even parity yellow=odd parity
                even = odd = None
                m = re.search(r"even=(\w+)", low)
                if m: even = m.group(1)
                m = re.search(r"odd=(\w+)", low)
                if m: odd = m.group(1)
                m = re.search(r"(\w+)=even", low)
                if m: even = m.group(1)
                m = re.search(r"(\w+)=odd", low)
                if m: odd = m.group(1)
                if even and odd and even in COLORS and odd in COLORS:
                    sym = symbols_hint[0] if len(symbols_hint) == 1 else None
                    parity = (even, odd, sym)
                    continue
                # "alternating blue,green": phase unknown from text
                # alone unless occupancy rows fix it; do not guess.
                continue
            m = re.fullmatch(
                r"RULE count target=color value=(\w+) n=(\d+) op==", ln)
            if m:
                count_rule = (m.group(1), int(m.group(2)))
                continue
            continue  # other legacy rules: not occupancy, ignored
        raise ValueError(f"unknown description line {ln!r}")

    if width is None:
        raise ValueError("description has no SIZE line")
    # Holes-only + forcing count: fill the rest.
    if count_rule and empty_marks and not any(
            c is not None for row in grid for c in row):
        color, n = count_rule
        if n == width * height - len(empty_marks) \
                and len(symbols_hint) == 1:
            for y in range(height):
                for x in range(width):
                    if (x, y) not in empty_marks:
                        grid[y][x] = (color, symbols_hint[0])
    if parity is not None:
        even, odd, sym = parity
        for y in range(height):
            for x in range(width):
                c = grid[y][x]
                if c is not None:
                    grid[y][x] = (even if (x + y) % 2 == 0 else odd,
                                  sym if sym else c[1])
    if not saw_occupancy:
        raise ValueError("description does not determine occupancy")
    if any(c is not None and c[0] == "?" for row in grid for c in row):
        raise ValueError("symbol-only runs without a colour rule")
    blocks = [Block(x=x, y=y, color=c[0], symbol=c[1])
              for y, row in enumerate(grid) for x, c in enumerate(row)
              if c is not None]
    if not blocks:
        raise ValueError("description describes an empty drawing")
    return Drawing.from_cells(width, height, blocks)


def _cells(drawing: Drawing) -> List[List[Cell]]:
    return [[(b.color, b.symbol) if (b := drawing.at(x, y)) else None
             for x in range(drawing.width)]
            for y in range(drawing.height)]


def _row_runs_text(row: List[Cell]) -> str:
    """Runs of one row: same-cell x positions merged with commas."""
    by_cell: Dict[Cell, List[int]] = {}
    order: List[Cell] = []
    for x, c in enumerate(row):
        if c is None:
            continue
        if c not in by_cell:
            by_cell[c] = []
            order.append(c)
        by_cell[c].append(x)
    parts = []
    for c in order:
        parts.append(f"{_spec_text(by_cell[c])} {c[0]} {c[1]}")
    return "; ".join(parts)


def _grouped_rows(grid: List[List[Cell]], y0=0, y1=None) -> List[str]:
    y1 = len(grid) if y1 is None else y1
    groups: Dict[str, List[int]] = {}
    order: List[str] = []
    for y in range(y0, y1):
        text = _row_runs_text(grid[y])
        if not text:
            continue
        if text not in groups:
            groups[text] = []
            order.append(text)
        groups[text].append(y)
    return [f"ROW {_spec_text(groups[t])}: {t}" for t in order]


def _candidates(drawing: Drawing) -> List[str]:
    w, h = drawing.width, drawing.height
    grid = _cells(drawing)
    head = f"SIZE {w} {h}"
    cands: List[str] = []

    def add(lines: List[str]):
        cands.append("\n".join([head] + lines + ["END"]))

    add(_grouped_rows(grid))

    # Fill dominant + deviations (deviations as grouped rows of
    # the difference, empty deviations written as . runs).
    counts = Counter(c for row in grid for c in row)
    base, _ = counts.most_common(1)[0]
    dev: List[List[Cell]] = []
    for row in grid:
        drow: List[Cell] = []
        for c in row:
            drow.append(None if c == base else (c if c else (".", ".")))
        dev.append(drow)
    lines = [f"FILL {base[0]} {base[1]}" if base else "FILL ."]
    groups: Dict[str, List[int]] = {}
    order: List[str] = []
    for y, drow in enumerate(dev):
        parts = []
        by: Dict[Cell, List[int]] = {}
        for x, c in enumerate(drow):
            if c is not None:
                by.setdefault(c, []).append(x)
        for c, xs in by.items():
            parts.append(f"{_spec_text(xs)} ." if c == (".", ".")
                         else f"{_spec_text(xs)} {c[0]} {c[1]}")
        text = "; ".join(parts)
        if text:
            if text not in groups:
                groups[text] = []; order.append(text)
            groups[text].append(y)
    lines += [f"ROW {_spec_text(groups[t])}: {t}" for t in order]
    add(lines)

    # Occupancy + parity (uniform symbol, two checkerboard colours).
    filled = [c for row in grid for c in row if c]
    if filled and len({c[1] for c in filled}) == 1:
        sym = filled[0][1]
        evens = {grid[y][x][0] for y in range(h) for x in range(w)
                 if grid[y][x] and (x + y) % 2 == 0}
        odds = {grid[y][x][0] for y in range(h) for x in range(w)
                if grid[y][x] and (x + y) % 2 == 1}
        if len(evens) == 1 and len(odds) == 1:
            occ = [[("?", sym) if c else None for c in row] for row in grid]
            # symbol-only rows: reuse grouped text, strip colour
            lines = []
            groups2: Dict[str, List[int]] = {}
            order2: List[str] = []
            for y, row in enumerate(occ):
                xs = [x for x, c in enumerate(row) if c]
                if not xs:
                    continue
                text = f"{_spec_text(xs)} {sym}"
                if text not in groups2:
                    groups2[text] = []; order2.append(text)
                groups2[text].append(y)
            lines += [f"ROW {_spec_text(groups2[t])}: {t}" for t in order2]
            lines.append(
                f"PARITY even={next(iter(evens))} "
                f"odd={next(iter(odds))} {sym}")
            add(lines)

    # Mirror domains.
    for axis, dw, dh in (("vertical", (w + 1) // 2, h),
                         ("horizontal", w, (h + 1) // 2),
                         ("both", (w + 1) // 2, (h + 1) // 2)):
        ok = True
        for y in range(h):
            for x in range(w):
                mx = w - 1 - x if axis in ("vertical", "both") else x
                my = h - 1 - y if axis in ("horizontal", "both") else y
                if grid[y][x] != grid[my][mx]:
                    ok = False
        if ok:
            sub = [row[:dw] for row in grid[:dh]]
            add(_grouped_rows(sub) + [f"MIRROR {axis}"])

    # Tiling: smallest exact periods.
    for py in range(1, h):
        if all(grid[y] == grid[y % py] for y in range(h)):
            for px in range(1, w):
                if all(grid[y][x] == grid[y][x % px]
                       for y in range(h) for x in range(w)):
                    sub = [row[:px] for row in grid[:py]]
                    add(_grouped_rows(sub) + [f"TILE {px} {py}"])
                    break
            break
    return cands


def canonical_description(drawing: Drawing) -> str:
    """Shortest engine-constructed description (relative reference,
    not a proven absolute minimum), verified to regenerate the
    drawing exactly before it is returned."""
    best = None
    for cand in _candidates(drawing):
        try:
            if regenerate_drawing(cand) == drawing:
                if best is None or len(cand) < len(best):
                    best = cand
        except ValueError:
            continue
    if best is None:
        raise ValueError("no canonical description regenerates drawing")
    return best


def canonical_length(drawing: Drawing) -> int:
    return len(" ".join(canonical_description(drawing).split()))
