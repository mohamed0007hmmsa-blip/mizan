"""Blocks: the unit of every drawing.

A block is one cell of the grid. Every point/space is a block.
A block carries BOTH attributes, and both are content:

* ``color`` -- a colour name, e.g. ``"red"``.
* ``symbol`` -- one writable unit, e.g. ``"="``, ``"*"``, ``"A"``,
  or an emoji token. A symbol is one token: a non-empty string
  with no whitespace and none of the canonical-text delimiters
  (``| ; : , =``), so a canonical description can be parsed back
  exactly.

Positions are planned in blocks along X (column, left to right)
and Y (row, top to bottom), both 0-based. ``x`` is the column,
``y`` is the row.

A ``Drawing`` is a rectangular grid of cells, each cell either
empty or holding one ``Block``.

This module is pure and deterministic: no I/O, no randomness,
no model calls, no fabricated data.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Tuple

__all__ = [
    "COLORS",
    "SYMBOLS",
    "LETTERS",
    "Block",
    "Drawing",
    "is_valid_token",
    "neighbours4",
]

#: Colour names a block may carry. The palette is a default only;
#: any token passing :func:`is_valid_token` is a usable colour.
COLORS: Tuple[str, ...] = (
    "red", "blue", "green", "yellow", "orange", "purple", "black", "white",
)

#: Symbol tokens a block may carry (default palette only).
SYMBOLS: Tuple[str, ...] = ("-", "*", "#", "+", "o", "/", "@", "~")

#: Letters are symbols too: the alphabet is general -- blocks,
#: symbols, letters, any writable input, emojis.
LETTERS: Tuple[str, ...] = tuple("ABCDEFGHIJKLMNOPQRSTUVWXYZ")

#: Characters that may not appear inside a colour or symbol token,
#: because the canonical text format uses them as delimiters.
_FORBIDDEN_IN_TOKEN = frozenset("|;:,= \t\n\r")


def is_valid_token(token: str) -> bool:
    """True iff ``token`` is one usable alphabet unit: a non-empty
    string with no whitespace and no canonical-text delimiter."""
    return (
        isinstance(token, str)
        and token != ""
        and not any(ch in _FORBIDDEN_IN_TOKEN for ch in token)
    )


def neighbours4(x: int, y: int) -> Tuple[Tuple[int, int], ...]:
    """The four side-sharing neighbours of cell ``(x, y)``.

    "Next to" means sharing a side, never diagonal.
    """
    return ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))


@dataclass(frozen=True)
class Block:
    """One cell of the grid, at block coordinates ``(x, y)``,
    carrying a colour AND a symbol."""

    x: int
    y: int
    color: str
    symbol: str

    def __post_init__(self) -> None:
        for name in ("x", "y"):
            value = getattr(self, name)
            if not isinstance(value, int) or isinstance(value, bool) or value < 0:
                raise ValueError(f"{name} must be a non-negative integer, got {value!r}")
        if not is_valid_token(self.color):
            raise ValueError(f"invalid colour token {self.color!r}")
        if not is_valid_token(self.symbol):
            raise ValueError(f"invalid symbol token {self.symbol!r}")

    @property
    def position(self) -> Tuple[int, int]:
        return (self.x, self.y)

    @property
    def key(self) -> Tuple[int, int, str, str]:
        """Canonical identity of this block, for exact comparison."""
        return (self.x, self.y, self.color, self.symbol)

    def to_dict(self) -> Dict[str, object]:
        return {"x": self.x, "y": self.y, "color": self.color, "symbol": self.symbol}

    @classmethod
    def from_dict(cls, data: Dict[str, object]) -> "Block":
        return cls(
            x=int(data["x"]),  # type: ignore[arg-type]
            y=int(data["y"]),  # type: ignore[arg-type]
            color=str(data["color"]),
            symbol=str(data["symbol"]),
        )


@dataclass(frozen=True)
class Drawing:
    """A rectangular grid of blocks.

    ``cells`` is a tuple of rows (``y``), each row a tuple of
    columns (``x``); an entry is a ``Block`` or ``None`` (empty
    cell). Every block in the grid must sit at its own ``(x, y)``.
    """

    width: int
    height: int
    cells: Tuple[Tuple[Optional[Block], ...], ...]

    def __post_init__(self) -> None:
        if not isinstance(self.width, int) or isinstance(self.width, bool) \
                or self.width <= 0:
            raise ValueError(f"width must be a positive integer, got {self.width!r}")
        if not isinstance(self.height, int) or isinstance(self.height, bool) \
                or self.height <= 0:
            raise ValueError(f"height must be a positive integer, got {self.height!r}")
        if len(self.cells) != self.height:
            raise ValueError(
                f"drawing needs {self.height} rows, got {len(self.cells)}")
        for y, row in enumerate(self.cells):
            if len(row) != self.width:
                raise ValueError(
                    f"row {y} needs {self.width} cells, got {len(row)}")
            for x, block in enumerate(row):
                if block is not None:
                    if not isinstance(block, Block):
                        raise ValueError(f"cell ({x}, {y}) is not a Block")
                    if (block.x, block.y) != (x, y):
                        raise ValueError(
                            f"block at ({x}, {y}) reports position "
                            f"({block.x}, {block.y})")

    @classmethod
    def empty(cls, width: int, height: int) -> "Drawing":
        """An all-empty grid of the given size."""
        return cls(
            width=int(width),
            height=int(height),
            cells=tuple(tuple(None for _ in range(int(width)))
                        for _ in range(int(height))),
        )

    @classmethod
    def from_cells(cls, width: int, height: int,
                   filled: Iterable[Block]) -> "Drawing":
        """Build a drawing from the filled blocks; every other cell
        is empty. Raises ValueError on a block outside the grid or
        on two blocks in one cell."""
        grid: List[List[Optional[Block]]] = [
            [None for _ in range(int(width))] for _ in range(int(height))
        ]
        for block in filled:
            if not (0 <= block.x < int(width) and 0 <= block.y < int(height)):
                raise ValueError(f"block {block!r} is outside the grid")
            if grid[block.y][block.x] is not None:
                raise ValueError(f"two blocks at ({block.x}, {block.y})")
            grid[block.y][block.x] = block
        return cls(
            width=int(width),
            height=int(height),
            cells=tuple(tuple(row) for row in grid),
        )

    def at(self, x: int, y: int) -> Optional[Block]:
        """The block at ``(x, y)``, or None if that cell is empty.
        Raises ValueError outside the grid."""
        if not (0 <= x < self.width and 0 <= y < self.height):
            raise ValueError(f"cell ({x}, {y}) is outside the grid")
        return self.cells[y][x]

    def filled_cells(self) -> Tuple[Block, ...]:
        """All filled blocks, in row-major order (y, then x)."""
        return tuple(
            block
            for row in self.cells
            for block in row
            if block is not None
        )

    @property
    def n_filled(self) -> int:
        return len(self.filled_cells())

    def count_by_color(self, color: str) -> int:
        return sum(1 for b in self.filled_cells() if b.color == color)

    def count_by_symbol(self, symbol: str) -> int:
        return sum(1 for b in self.filled_cells() if b.symbol == symbol)

    def colors_used(self) -> Tuple[str, ...]:
        return tuple(sorted({b.color for b in self.filled_cells()}))

    def symbols_used(self) -> Tuple[str, ...]:
        return tuple(sorted({b.symbol for b in self.filled_cells()}))

    def is_symmetric(self, axis: str) -> bool:
        """True iff the drawing mirrors itself across ``axis``:
        ``"vertical"`` (left-right mirror, x -> width-1-x),
        ``"horizontal"`` (top-bottom mirror, y -> height-1-y), or
        ``"both"`` (mirrors across both axes at once). Mirroring
        forces filled-ness too: the mirror of a filled cell must
        be filled with the same block, and the mirror of an empty
        cell must be empty (else that filled mirror's own mirror
        would be missing)."""
        if axis == "vertical":
            mirror = lambda x, y: (self.width - 1 - x, y)  # noqa: E731
        elif axis == "horizontal":
            mirror = lambda x, y: (x, self.height - 1 - y)  # noqa: E731
        elif axis == "both":
            return (self.is_symmetric("vertical")
                    and self.is_symmetric("horizontal"))
        else:
            raise ValueError(f"unknown symmetry axis {axis!r}")
        for block in self.filled_cells():
            mx, my = mirror(block.x, block.y)
            other = self.cells[my][mx]
            if other is None or (other.color, other.symbol) != (block.color, block.symbol):
                return False
        return True

    def rows_as_text(self) -> Tuple[str, ...]:
        """One string per row, in the canonical row format: cells
        comma-joined, each filled cell as ``color=symbol`` and
        ``.`` for an empty cell. Lossless -- both attributes of
        every block are content, so both are shown. This is the
        same row text the READ prompt shows and the verifier
        parses (see ``engine/textgen.read_prompt`` and
        ``engine.verify``)."""
        return tuple(
            ",".join(block.color + "=" + block.symbol
                     if block is not None else "."
                     for block in row)
            for row in self.cells
        )

    def to_dict(self) -> Dict[str, object]:
        return {
            "width": self.width,
            "height": self.height,
            "cells": [b.to_dict() for b in self.filled_cells()],
        }

    @classmethod
    def from_dict(cls, data: Dict[str, object]) -> "Drawing":
        return cls.from_cells(
            int(data["width"]),  # type: ignore[arg-type]
            int(data["height"]),  # type: ignore[arg-type]
            [Block.from_dict(b) for b in data["cells"]],  # type: ignore[arg-type]
        )
