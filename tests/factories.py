"""Shared fixtures for the rebuilt-engine tests.

Everything here is built from the engine's own constructors --
no mock data, no hand-written task files. A fixture is a small,
fully specified drawing / rule / task the tests can reason about
exactly.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from engine.blocks import Block, Drawing  # noqa: E402
from engine.program import Rule, Task, rule_params  # noqa: E402

ALPHABET = ("-", "*", "#", "+")
COLORS = ("red", "blue", "green", "yellow")


def rule(kind, **values):
    """One rule, built through the canonical parameter order."""
    return Rule(kind=kind, params=rule_params(kind, **values))


def drawing_3x3_cross():
    """A 3x3 plus: centre (1,1) blue '+', arms red '#'.

    Filled cells: (1,0) (0,1) (1,1) (2,1) (1,2).
    """
    return Drawing.from_cells(3, 3, [
        Block(1, 0, "red", "#"),
        Block(0, 1, "red", "#"),
        Block(1, 1, "blue", "+"),
        Block(2, 1, "red", "#"),
        Block(1, 2, "red", "#"),
    ])


def drawing_5x5_cross():
    """The Mercury WRITE 101 shape: a 5x5 cross, 9 filled cells."""
    cells = [(2, 0), (2, 1), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2),
             (2, 3), (2, 4)]
    return Drawing.from_cells(5, 5, [
        Block(x, y, "blue", "*") for (x, y) in cells
    ])


def task_3x3_cross():
    """A small hand-built task: 3x3 cross, 2 rules, non-unique
    by construction (no uniqueness loop run)."""
    ideal = drawing_3x3_cross()
    rules = (
        rule("count", target="color", value="red", n="4", op="=="),
        rule("count", target="color", value="blue", n="1", op="=="),
    )
    return Task(
        task_id="T00000001",
        seed=1, width=3, height=3, shape_kind="cross",
        symbol_mode="constrained", allowed_symbols=ALPHABET,
        allowed_colors=COLORS, rules=rules, ideal=ideal,
        description="", prompt="",
    )


def task_5x5_cross_mercury():
    """The old Mercury WRITE 101 task, reconstructed EXACTLY
    from runs/mercury-p2-20261209.jsonl (first record, seed 101):
    5x5, shape cross, mode unconstrained, symbols
    -,*,#,+,A,B,C,D, rules equal_division green/blue/red each 3,
    exclusion (1,4), position (3,2) green *.

    The old ideal (from the record's ideal_rows) is a full top
    row plus a vertical bar at x=3 -- NOT a cross: 9 filled
    cells, 3 of each colour green/blue/red.
    """
    ideal = Drawing.from_cells(5, 5, [
        Block(0, 0, "red", "B"),
        Block(1, 0, "red", "+"),
        Block(2, 0, "blue", "C"),
        Block(3, 0, "green", "C"),
        Block(4, 0, "blue", "A"),
        Block(3, 1, "red", "+"),
        Block(3, 2, "green", "*"),
        Block(3, 3, "green", "C"),
        Block(3, 4, "blue", "D"),
    ])
    rules = (
        rule("equal_division", target="color",
             values="green,blue,red", each="3"),
        rule("exclusion", x0="1", y0="4", x1="1", y1="4"),
        rule("position", x="3", y="2", color="green", symbol="*"),
    )
    return Task(
        task_id="T00000065-cross-equal_division-exclusion-position",
        seed=101, width=5, height=5,
        shape_kind="cross", symbol_mode="unconstrained",
        allowed_symbols=("-", "*", "#", "+", "A", "B", "C", "D"),
        allowed_colors=COLORS,
        rules=rules, ideal=ideal, description="", prompt="",
    )


def mercury_write101_drawing():
    """Mercury's actual WRITE 101 reply, from the same record
    (raw_response text): a centred cross of '*' cells, 3 of each
    colour green/blue/red, 9 filled cells. On the old engine it
    scored 1.0 although it differs from the ideal in 15/25
    cells."""
    return Drawing.from_cells(5, 5, [
        Block(2, 0, "green", "*"),
        Block(2, 1, "blue", "*"),
        Block(0, 2, "blue", "*"),
        Block(1, 2, "red", "*"),
        Block(2, 2, "red", "*"),
        Block(3, 2, "green", "*"),
        Block(4, 2, "red", "*"),
        Block(2, 3, "blue", "*"),
        Block(2, 4, "green", "*"),
    ])
