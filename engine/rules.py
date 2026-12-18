"""General rules: the ONE rule system, checking, canonical text, feasibility.

The rule is the reference: a drawing is judged only against the
rules of its task, never by matching cells to a picture. Whether
the rule set admits exactly one drawing is a separate question,
answered by ``engine/uniqueness.py`` -- this module only checks
rules and proves feasibility.

There is exactly ONE rule type in this project:
``engine/program.py``'s ``Rule`` (a kind + canonical sorted
parameter tuple), with exactly ONE checker in this module.
Generation, verification, the text engine and the inference
family all use this one system; a rule parsed back from text is
the same rule.

Rule kinds (general, parameterized -- no particular shape, symbol,
or example is the spec). One semantics per kind, frozen here:

* ``count`` -- exactly / at-least / at-most ``n`` blocks whose
  colour (``target=color``) or symbol (``target=symbol``) is
  ``value``.
* ``percentage`` -- ``p`` percent of all filled blocks hold the
  target value, compared with ``op``. Required count is half-up
  in exact integer arithmetic. Over an empty drawing the rule is
  satisfied only when p == 0.
* ``mixed`` -- exactly ``n1`` blocks hold ``value1`` of the
  target, and ``p2`` percent of the REMAINING blocks hold
  ``value2`` of the target (half-up).
* ``equal_division`` -- the filled blocks are divided equally
  among the listed values of the target: each listed value holds
  exactly ``each`` cells, AND the total filled is exactly
  ``len(values) * each`` (no cells outside the division).
* ``adjacency_ban`` -- no block of the ``first`` side may sit
  next to a block of the ``second`` side, within ``radius``, in
  ``direction``.
* ``adjacency_require`` -- EVERY block of the ``first`` side
  must have a block of the ``second`` side next to it, within
  ``radius``, in ``direction``.
  "Next to" means sharing a side, never diagonal. Radius 1,
  any direction: the four side-sharing neighbours. Radius 1,
  left/right: the immediate neighbour on that side. Radius 2 is
  horizontal only: same row, one or two block-steps away.
  A side is written ``color:red`` or ``symbol:*``.
* ``position`` -- the block at ``(x, y)`` must be exactly the
  given colour and symbol.
* ``symmetry`` -- the drawing mirrors itself on ``axis``
  (``vertical``, ``horizontal`` or ``both``). Force only.
* ``tiling`` -- the pattern repeats with period
  (``period_x``, ``period_y``): where the shape continues by
  (period_x, 0), (0, period_y) or (period_x, period_y), the
  block must repeat (colour and symbol). Empty cells are not
  constrained -- a finite shape cannot extend its pattern past
  its own edge.
* ``exclusion`` -- a rectangle of the grid stays empty.
* ``construction`` -- a built shape (pyramid only): every
  pyramid cell below the apex (``apex_x``, ``apex_y``) for
  ``rows`` rows must be filled (rows of widths 1, 3, 5, ...).

A new kind is added by extending ``RULE_KINDS`` in
``engine/program.py`` and adding one branch to the dispatcher
in this module -- there is no separate registry, because there
is only one rule type. A kind with no checker is refused loudly
(``UnknownRuleKind``), never silently ignored.

Feasibility: :func:`validate_rule_set` checks a rule set against
the drawing bounds at generation time. A rule set that cannot be
satisfied is never issued: provable infeasibility raises
``InfeasibleRuleSet``. The generator normally supplies the
drawing it constructed as the witness, which makes the check
exact and fast; without a witness a bounded search is attempted,
and if the search cannot settle the question it raises
``FeasibilityUnproven`` instead of guessing.

Conventions frozen here: percentages round half-up in exact
integer arithmetic; a percentage over an empty drawing is
satisfied only when p == 0; a rule whose scope is empty on the
given bounds (a tiling with no shifted partner cell, symmetry
forced on an axis that is the identity) is infeasible rather
than vacuously true.

This module is pure and deterministic: no I/O, no randomness,
no model calls, no fabricated data. It imports only
``engine/blocks.py``, ``engine/program.py`` and
``engine/textgen.py`` (for the canonical rule text).
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

try:  # normal case: imported as engine.rules
    from .blocks import Block, Drawing
    from .program import RULE_KINDS, Rule, rule_params
    from .textgen import describe_rule as _describe_rule_text
    from .textgen import parse_rule_line as _parse_rule_line
except ImportError:  # loaded as a top-level module
    from engine.blocks import Block, Drawing  # type: ignore[no-redef]
    from engine.program import RULE_KINDS, Rule, rule_params  # type: ignore[no-redef]
    from engine.textgen import describe_rule as _describe_rule_text  # type: ignore[no-redef]
    from engine.textgen import parse_rule_line as _parse_rule_line  # type: ignore[no-redef]

__all__ = [
    "RuleResult",
    "RULE_KINDS",
    "TEST_A_KINDS",
    "TEST_B_KINDS",
    "get_rule_class",
    "describe_rule",
    "parse_rule_text",
    "rule_identity",
    "check_rule",
    "check_rules",
    "rule_has_witness",
    "rule_is_contentful",
    "contentful_rules_satisfied",
    "half_up",
    "percent_to_count",
    "validate_rule_set",
    "find_witness",
    "FeasibilityReport",
    "InfeasibleRuleSet",
    "FeasibilityUnproven",
    "UnknownRuleKind",
]

# ---------------------------------------------------------------------------
# Kinds and test partition
# ---------------------------------------------------------------------------

#: TEST A -- executing the drawing precisely (structural rules).
TEST_A_KINDS: Tuple[str, ...] = (
    "position", "symmetry", "tiling", "exclusion", "construction",
)

#: TEST B -- executing the GLOBAL rules for the drawing.
TEST_B_KINDS: Tuple[str, ...] = (
    "count", "percentage", "mixed", "equal_division",
    "adjacency_ban", "adjacency_require",
)


# ---------------------------------------------------------------------------
# Errors
# ---------------------------------------------------------------------------


class InfeasibleRuleSet(ValueError):
    """A rule set that cannot be satisfied within the given bounds.
    Such a set must never be issued as a task."""


class FeasibilityUnproven(ValueError):
    """Feasibility could not be settled within the search budget.
    Distinct from infeasible: the set may be feasible, but no
    witness was found and unsatisfiability was not proven. The
    generator must supply its constructed drawing as the witness
    instead of issuing on this answer."""


class UnknownRuleKind(ValueError):
    """A rule kind with no checker. Fail loudly: a rule the engine
    cannot check must never be silently ignored."""


# ---------------------------------------------------------------------------
# Exact integer helpers
# ---------------------------------------------------------------------------


def half_up(x: float) -> int:
    """Half-up rounding: floor(x + 0.5). 3.5 -> 4, 2.5 -> 3."""
    return int(math.floor(x + 0.5))


def percent_to_count(p: int, total: int) -> int:
    """Required count for ``p`` percent of ``total``, half-up, in
    exact integer arithmetic: ``(2*p*total + 100) // 200``. The float
    form disagrees at some (p, total) pairs, so it is never used."""
    if total <= 0:
        return 0
    return (2 * p * total + 100) // 200


# ---------------------------------------------------------------------------
# Results
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RuleResult:
    """One rule's verdict. Verification is exact: a rule is
    satisfied or it is not; there is no partial credit per rule.
    ``detail`` is machine-readable evidence; ``evidence`` is one
    human-readable sentence. ``rule_id`` is the rule's canonical
    text, so a verdict is traceable to exactly the rule it is
    about."""

    rule_id: str
    rule_kind: str
    satisfied: bool
    detail: dict = field(default_factory=dict)
    evidence: str = ""


# ---------------------------------------------------------------------------
# Rule coercion and canonical text
# ---------------------------------------------------------------------------


def _coerce_rule(rule: Any) -> Rule:
    """Accept a ``program.Rule`` (normal case) or a dict of the
    form ``{"kind": ..., "params": {...}}``. Anything else, or a
    kind with no checker, raises loudly."""
    if isinstance(rule, Rule):
        return rule
    if isinstance(rule, dict):
        kind = str(rule.get("kind", ""))
        params = rule.get("params", {})
        if not isinstance(params, dict):
            raise ValueError(f"rule params must be a dict, got {params!r}")
        if kind not in RULE_KINDS:
            raise UnknownRuleKind(
                f"no checker registered for rule kind {kind!r}")
        return Rule(kind, rule_params(
            kind, **{str(k): str(v) for k, v in params.items()}))
    raise UnknownRuleKind(f"cannot check rule of type {type(rule)!r}")


def get_rule_class(kind: str) -> Callable[[Rule, Drawing], RuleResult]:
    """The checker function for ``kind``. Raises UnknownRuleKind
    for a kind with no checker -- the single registry is this
    dispatch table."""
    try:
        return _CHECKERS[kind]
    except KeyError:
        raise UnknownRuleKind(
            f"no checker registered for rule kind {kind!r}") from None


def describe_rule(rule: Any) -> str:
    """The canonical one-line text stating ``rule`` exactly, in
    the unified vocabulary (``RULE <kind> <params>``)."""
    return _describe_rule_text(_coerce_rule(rule))


def parse_rule_text(text: str) -> Rule:
    """Parse one canonical rule line back into a Rule. Accepts the
    line with or without the leading ``RULE `` word. Raises
    ValueError on malformed text, UnknownRuleKind on an unknown
    kind. ``describe_rule(parse_rule_text(t)) == t`` for every
    canonical line (round-trip)."""
    import re

    text = str(text).strip()
    if not text:
        raise ValueError("empty rule text")
    # Model answers may carry sentence punctuation after the
    # rule (the format hint ends its last example with a full
    # stop). One trailing "." or ";" is not part of the rule.
    if text.endswith((".", ";")):
        text = text[:-1].rstrip()
    kind = re.match(r"(?:RULE )?(\S+)", text)
    if kind is not None and kind.group(1) not in RULE_KINDS:
        raise UnknownRuleKind(
            f"no checker registered for rule kind {kind.group(1)!r}")
    if not text.startswith("RULE "):
        text = "RULE " + text
    return _parse_rule_line(text)


def rule_identity(rule: Any) -> str:
    """Canonical identity of a rule for exact comparison: its
    canonical text. Two rules state the same content iff their
    identities are equal."""
    return describe_rule(rule)


# ---------------------------------------------------------------------------
# Shared helpers for the checkers
# ---------------------------------------------------------------------------


def _compare(op: str, observed: int, required: int) -> bool:
    if op == "==":
        return observed == required
    if op == ">=":
        return observed >= required
    if op == "<=":
        return observed <= required
    raise ValueError(f"unknown comparison op {op!r}")


def _op_word(op: str) -> str:
    return {"==": "exactly", ">=": "at least", "<=": "at most"}[op]


def _pick(block: Block, target: str) -> str:
    if target == "color":
        return block.color
    if target == "symbol":
        return block.symbol
    raise ValueError(f"unknown rule target {target!r}")


def _matches_side(side: str, block: Block) -> bool:
    kind, _, value = side.partition(":")
    if kind not in ("color", "symbol"):
        raise ValueError(f"bad adjacency side {side!r}")
    return _pick(block, kind) == value


def _cells_in_direction(width: int, height: int, x: int, y: int,
                        radius: int, direction: str) -> List[Tuple[int, int]]:
    """Cells that count as "next to" ``(x, y)`` under the rule.

    Radius 1, any direction: the four side-sharing neighbours.
    Radius 1, left/right: the immediate neighbour on that side.
    Radius 2: horizontal only (same row, one or two block-steps
    away); the direction restricts the side, "any" takes both.
    """
    out: List[Tuple[int, int]] = []
    if radius == 1:
        if direction in ("any", "left"):
            out.append((x - 1, y))
        if direction in ("any", "right"):
            out.append((x + 1, y))
        if direction == "any":
            out.append((x, y - 1))
            out.append((x, y + 1))
    elif radius == 2:
        steps = (1, 2)
        if direction in ("any", "left"):
            out.extend((x - s, y) for s in steps)
        if direction in ("any", "right"):
            out.extend((x + s, y) for s in steps)
    else:
        raise ValueError(f"adjacency radius must be 1 or 2, got {radius!r}")
    if direction not in ("any", "left", "right"):
        raise ValueError(f"unknown adjacency direction {direction!r}")
    return [(cx, cy) for (cx, cy) in out
            if 0 <= cx < width and 0 <= cy < height]


def _pyramid_cells(apex_x: int, apex_y: int, rows: int) -> List[Tuple[int, int]]:
    cells = []
    for i in range(rows):
        y = apex_y + i
        for x in range(apex_x - i, apex_x + i + 1):
            cells.append((x, y))
    return cells


# ---------------------------------------------------------------------------
# Checkers: one function per kind, one semantics per kind.
# Each takes a coerced program.Rule and a Drawing and returns a
# RuleResult whose rule_id is the rule's canonical text.
# ---------------------------------------------------------------------------


def _check_count(rule: Rule, drawing: Drawing) -> RuleResult:
    target, value = rule.get("target"), rule.get("value")
    n = int(rule.get("n"))
    op = rule.get("op")
    observed = sum(1 for b in drawing.filled_cells()
                   if _pick(b, target) == value)
    ok = _compare(op, observed, n)
    return RuleResult(
        rule_id=describe_rule(rule), rule_kind="count", satisfied=ok,
        detail={"observed": observed, "required": n, "op": op},
        evidence=(f"count of {target} {value} is {observed}, "
                  f"required {_op_word(op)} {n}"))


def _check_percentage(rule: Rule, drawing: Drawing) -> RuleResult:
    target, value = rule.get("target"), rule.get("value")
    p = int(rule.get("p"))
    op = rule.get("op")
    total = drawing.n_filled
    observed = sum(1 for b in drawing.filled_cells()
                   if _pick(b, target) == value)
    if total == 0:
        ok = (p == 0)
        required = 0
    else:
        required = percent_to_count(p, total)
        ok = _compare(op, observed, required)
    return RuleResult(
        rule_id=describe_rule(rule), rule_kind="percentage", satisfied=ok,
        detail={"observed": observed, "required": required,
                "p": p, "op": op, "total_filled": total},
        evidence=(f"{p}% of {total} filled cells holding {target} "
                  f"{value} is {observed}, "
                  f"required {_op_word(op)} {required}"))


def _check_mixed(rule: Rule, drawing: Drawing) -> RuleResult:
    target = rule.get("target")
    value1, n1 = rule.get("value1"), int(rule.get("n1"))
    value2, p2 = rule.get("value2"), int(rule.get("p2"))
    filled = drawing.filled_cells()
    observed1 = sum(1 for b in filled if _pick(b, target) == value1)
    rest = [b for b in filled if _pick(b, target) != value1]
    need2 = percent_to_count(p2, len(rest)) if rest else 0
    observed2 = sum(1 for b in rest if _pick(b, target) == value2)
    ok = observed1 == n1 and observed2 == need2
    return RuleResult(
        rule_id=describe_rule(rule), rule_kind="mixed", satisfied=ok,
        detail={"observed1": observed1, "required1": n1,
                "observed2": observed2, "required2": need2,
                "rest": len(rest)},
        evidence=(f"mixed: {observed1} blocks hold {target} {value1} "
                  f"(required exactly {n1}); {observed2} of the "
                  f"{len(rest)} remaining hold {target} {value2} "
                  f"(required {need2})"))


def _check_equal_division(rule: Rule, drawing: Drawing) -> RuleResult:
    target = rule.get("target")
    values = rule.get("values").split(",")
    each = int(rule.get("each"))
    filled = drawing.filled_cells()
    counts = {v: sum(1 for b in filled if _pick(b, target) == v)
              for v in values}
    total = len(values) * each
    ok = (drawing.n_filled == total
          and all(c == each for c in counts.values()))
    return RuleResult(
        rule_id=describe_rule(rule), rule_kind="equal_division",
        satisfied=ok,
        detail={"counts": counts, "each": each, "total": total,
                "total_filled": drawing.n_filled},
        evidence=(f"equal division of {total} among {target}s "
                  f"{values}: counts {counts}, each must be {each} "
                  f"and total filled must be {total}"))


def _check_adjacency(rule: Rule, drawing: Drawing) -> RuleResult:
    first, second = rule.get("first"), rule.get("second")
    direction = rule.get("direction")
    radius = int(rule.get("radius"))
    kind = rule.kind
    a_cells = [(b.x, b.y) for b in drawing.filled_cells()
               if _matches_side(first, b)]

    def _has_neighbour(x: int, y: int) -> bool:
        for (cx, cy) in _cells_in_direction(
                drawing.width, drawing.height, x, y, radius, direction):
            if (cx, cy) == (x, y):
                continue
            other = drawing.at(cx, cy)
            if other is not None and _matches_side(second, other):
                return True
        return False

    if kind == "adjacency_ban":
        bad = [(x, y) for (x, y) in a_cells if _has_neighbour(x, y)]
        ok = not bad
        detail: dict = {"violating_cells": bad}
        evidence = (f"adjacency ban: {len(bad)} cell(s) holding "
                    f"{first} have {second} next to them "
                    f"(radius {radius}, {direction})")
    else:  # adjacency_require: EVERY first-side cell needs a neighbour.
        missing = [(x, y) for (x, y) in a_cells if not _has_neighbour(x, y)]
        ok = not missing
        detail = {"cells_without_neighbour": missing}
        evidence = (f"adjacency requirement: {len(missing)} cell(s) "
                    f"holding {first} lack {second} next to them "
                    f"(radius {radius}, {direction})")
    return RuleResult(rule_id=describe_rule(rule), rule_kind=kind,
                      satisfied=ok, detail=detail, evidence=evidence)


def _check_position(rule: Rule, drawing: Drawing) -> RuleResult:
    x, y = int(rule.get("x")), int(rule.get("y"))
    color, symbol = rule.get("color"), rule.get("symbol")
    if not (0 <= x < drawing.width and 0 <= y < drawing.height):
        return RuleResult(
            rule_id=describe_rule(rule), rule_kind="position",
            satisfied=False, detail={"out_of_bounds": True},
            evidence=f"position ({x}, {y}) is outside the grid")
    block = drawing.at(x, y)
    ok = (block is not None and block.color == color
          and block.symbol == symbol)
    return RuleResult(
        rule_id=describe_rule(rule), rule_kind="position", satisfied=ok,
        detail={"x": x, "y": y},
        evidence=(f"position ({x}, {y}) must hold {color} {symbol}; "
                  f"it holds "
                  f"{(block.color + ':' + block.symbol) if block else 'nothing'}"))


def _check_symmetry(rule: Rule, drawing: Drawing) -> RuleResult:
    axis = rule.get("axis")
    if axis == "both":
        symmetric = (drawing.is_symmetric("vertical")
                     and drawing.is_symmetric("horizontal"))
    elif axis in ("vertical", "horizontal"):
        symmetric = drawing.is_symmetric(axis)
    else:
        raise ValueError(f"unknown symmetry axis {axis!r}")
    return RuleResult(
        rule_id=describe_rule(rule), rule_kind="symmetry",
        satisfied=symmetric,
        detail={"symmetric": symmetric, "axis": axis},
        evidence=(f"drawing is {'symmetric' if symmetric else 'not symmetric'} "
                  f"across the {axis} axis"))


def _check_tiling(rule: Rule, drawing: Drawing) -> RuleResult:
    px, py = int(rule.get("period_x")), int(rule.get("period_y"))
    mismatches = []
    for b in drawing.filled_cells():
        for (ox, oy) in ((px, 0), (0, py), (px, py)):
            nx, ny = b.x + ox, b.y + oy
            if 0 <= nx < drawing.width and 0 <= ny < drawing.height:
                other = drawing.at(nx, ny)
                if other is not None and (other.color, other.symbol) != (b.color, b.symbol):
                    mismatches.append(((b.x, b.y), (nx, ny)))
    ok = not mismatches
    return RuleResult(
        rule_id=describe_rule(rule), rule_kind="tiling", satisfied=ok,
        detail={"mismatched_pairs": mismatches},
        evidence=(f"tiling with period ({px}, {py}): "
                  f"{len(mismatches)} mismatched shifted pair(s)"))


def _check_exclusion(rule: Rule, drawing: Drawing) -> RuleResult:
    x0, y0 = int(rule.get("x0")), int(rule.get("y0"))
    x1, y1 = int(rule.get("x1")), int(rule.get("y1"))
    filled = []
    for y in range(y0, y1 + 1):
        for x in range(x0, x1 + 1):
            if 0 <= x < drawing.width and 0 <= y < drawing.height:
                if drawing.at(x, y) is not None:
                    filled.append((x, y))
    ok = not filled
    rect = (x0, y0, x1, y1)
    return RuleResult(
        rule_id=describe_rule(rule), rule_kind="exclusion", satisfied=ok,
        detail={"filled_cells": filled},
        evidence=(f"exclusion zone {rect} has "
                  f"{len(filled)} filled cell(s)" if filled else
                  f"exclusion zone {rect} is empty as required"))


def _check_construction(rule: Rule, drawing: Drawing) -> RuleResult:
    shape = rule.get("shape")
    apex_x, apex_y = int(rule.get("apex_x")), int(rule.get("apex_y"))
    rows = int(rule.get("rows"))
    if shape != "pyramid":
        raise ValueError(f"unknown construction shape {shape!r}")
    cells = _pyramid_cells(apex_x, apex_y, rows)
    empty_cells = [(x, y) for (x, y) in cells
                   if not (0 <= x < drawing.width
                           and 0 <= y < drawing.height)
                   or drawing.at(x, y) is None]
    ok = not empty_cells
    return RuleResult(
        rule_id=describe_rule(rule), rule_kind="construction",
        satisfied=ok,
        detail={"empty_pyramid_cells": empty_cells},
        evidence=(f"pyramid apex ({apex_x}, {apex_y}), {rows} rows: "
                  f"{len(empty_cells)} empty cell(s)"))


_CHECKERS: Dict[str, Callable[[Rule, Drawing], RuleResult]] = {
    "count": _check_count,
    "percentage": _check_percentage,
    "mixed": _check_mixed,
    "equal_division": _check_equal_division,
    "adjacency_ban": _check_adjacency,
    "adjacency_require": _check_adjacency,
    "position": _check_position,
    "symmetry": _check_symmetry,
    "tiling": _check_tiling,
    "exclusion": _check_exclusion,
    "construction": _check_construction,
}


# ---------------------------------------------------------------------------
# Dispatcher
# ---------------------------------------------------------------------------


def check_rule(rule: Any, drawing: Drawing) -> RuleResult:
    """Check one rule against a drawing. Raises UnknownRuleKind for
    a kind with no checker -- never a silent pass."""
    coerced = _coerce_rule(rule)
    checker = get_rule_class(coerced.kind)
    return checker(coerced, drawing)


def check_rules(rules: Sequence[Any], drawing: Drawing) -> List[RuleResult]:
    """Check every rule against a drawing, in order."""
    return [check_rule(rule, drawing) for rule in rules]


# ---------------------------------------------------------------------------
# Contentful satisfaction: non-vacuous rule satisfaction
# ---------------------------------------------------------------------------
#
# Raw "rules satisfied" is inflated by vacuous satisfaction: an
# EMPTY drawing satisfies 20/22 rules on task 319 (seed 319, 7x7),
# because most of the rules are negative or conditional -- a count
# of 0, a ban with no first-side cell, a symmetry no cell can
# break. The closeness tie-break must therefore count CONTENTFUL
# satisfaction: a rule counts as contentfully satisfied only when
# it is satisfied AND the drawing holds a witness cell for the
# rule's subject. Definition (experiments team's Round 3
# measurement, research/live-run-preparation-round3.md §13.3):
#
# * count / percentage: a filled cell holding the target value.
# * mixed: a filled cell holding value1 or value2 of the target.
# * equal_division: a filled cell holding one of the listed values.
# * adjacency_ban / adjacency_require: a filled cell matching the
#   first side (the side the rule constrains).
# * position: the pinned cell filled (satisfaction already implies
#   the exact colour and symbol; the witness is the cell itself).
# * symmetry / tiling / construction: any filled cell.
# * exclusion: always contentful when satisfied. The rule's subject
#   is the rectangle STAYING empty; there is no witness cell to
#   demand -- the drawing keeping it empty IS the content. (This is
#   why the empty drawing on task 319 still scores 5 contentful:
#   its 5 exclusion rules. The other 15 satisfied rules are
#   vacuous.)
#
# On task 319 this gives: empty drawing raw 20, contentful 5;
# ideal drawing raw 22, contentful 13 -- the real gap raw hides.


def rule_has_witness(rule: Any, drawing: Drawing) -> bool:
    """True iff ``drawing`` holds a witness cell for ``rule``'s
    subject (per-kind table above). Says nothing about
    satisfaction: a rule can have a witness and still fail (e.g.
    a count of 12 with 11 green cells present)."""
    coerced = _coerce_rule(rule)
    kind = coerced.kind
    filled = drawing.filled_cells()
    if kind in ("count", "percentage"):
        target, value = coerced.get("target"), coerced.get("value")
        return any(_pick(b, target) == value for b in filled)
    if kind == "mixed":
        target = coerced.get("target")
        values = (coerced.get("value1"), coerced.get("value2"))
        return any(_pick(b, target) in values for b in filled)
    if kind == "equal_division":
        target = coerced.get("target")
        values = coerced.get("values").split(",")
        return any(_pick(b, target) in values for b in filled)
    if kind in ("adjacency_ban", "adjacency_require"):
        first = coerced.get("first")
        return any(_matches_side(first, b) for b in filled)
    if kind == "position":
        x, y = int(coerced.get("x")), int(coerced.get("y"))
        return drawing.at(x, y) is not None
    if kind in ("symmetry", "tiling", "construction"):
        return drawing.n_filled > 0
    if kind == "exclusion":
        # No witness cell exists for a rule about staying empty;
        # the kept-empty rectangle IS the content.
        return True
    raise UnknownRuleKind(
        f"no witness rule for rule kind {kind!r}")


def rule_is_contentful(rule: Any, drawing: Drawing) -> bool:
    """True iff ``rule`` is satisfied by ``drawing`` AND the
    satisfaction is non-vacuous (see :func:`rule_has_witness`).
    Contentful implies satisfied; a satisfied rule with no
    witness is vacuous, not contentful."""
    return (check_rule(rule, drawing).satisfied
            and rule_has_witness(rule, drawing))


def contentful_rules_satisfied(rules: Sequence[Any],
                               drawing: Drawing) -> int:
    """How many of ``rules`` are contentfully satisfied by
    ``drawing`` (satisfied AND witnessed, per
    :func:`rule_is_contentful`)."""
    return sum(1 for r in rules if rule_is_contentful(r, drawing))


# ---------------------------------------------------------------------------
# Feasibility vs bounds
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class FeasibilityReport:
    """Outcome of :func:`validate_rule_set`.

    ``feasible`` is True only when proven (a witness drawing was
    checked against every rule). A returned report always has a
    proven witness; the search path without a witness raises
    instead of returning.
    """

    feasible: bool
    proven: bool
    witness: Optional[Drawing]
    reasons: Tuple[str, ...] = ()


def _rect_cells(rect: Tuple[int, int, int, int]) -> List[Tuple[int, int]]:
    x0, y0, x1, y1 = rect
    return [(x, y) for y in range(y0, y1 + 1) for x in range(x0, x1 + 1)]


def _static_feasibility(rules: Sequence[Rule], width: int, height: int,
                        alphabet: Sequence[str],
                        colors: Sequence[str]) -> List[str]:
    """Exact static contradictions. Returns a list of reasons; empty
    means no contradiction was found statically (not a proof of
    feasibility -- that needs a witness)."""
    reasons: List[str] = []
    n_cells = width * height
    exclusion_cells = set()
    positions: Dict[Tuple[int, int], str] = {}
    adjacency_pairs = set()
    exact_counts: List[Tuple[Tuple[str, str], int]] = []

    def _in_bounds(x: int, y: int) -> bool:
        return 0 <= x < width and 0 <= y < height

    for rule in rules:
        kind = rule.kind
        if kind == "count":
            if rule.get("op") == "==":
                n = int(rule.get("n"))
                if n > n_cells:
                    reasons.append(
                        f"count of {rule.get('target')} "
                        f"{rule.get('value')} == {n} exceeds "
                        f"{n_cells} cells")
                    continue
                exact_counts.append(
                    ((rule.get("target"), rule.get("value")), n))
        elif kind == "percentage":
            if rule.get("op") == "==" and int(rule.get("p")) > 100:
                reasons.append(f"percent {rule.get('p')} exceeds 100")
        elif kind == "mixed":
            if int(rule.get("n1")) > n_cells:
                reasons.append(
                    f"mixed count {rule.get('n1')} exceeds {n_cells} cells")
            if int(rule.get("p2")) > 100:
                reasons.append(f"mixed percent {rule.get('p2')} exceeds 100")
        elif kind == "equal_division":
            total = int(rule.get("each")) * len(rule.get("values").split(","))
            if total > n_cells:
                reasons.append(
                    f"equal division total {total} exceeds {n_cells} cells")
        elif kind == "position":
            x, y = int(rule.get("x")), int(rule.get("y"))
            if not _in_bounds(x, y):
                reasons.append(
                    f"position ({x}, {y}) is outside the "
                    f"{width}x{height} grid")
            else:
                key = (x, y)
                want = f"{rule.get('color')}:{rule.get('symbol')}"
                if key in positions and positions[key] != want:
                    reasons.append(
                        f"two position rules disagree at ({x}, {y}): "
                        f"{positions[key]} vs {want}")
                positions[key] = want
        elif kind == "exclusion":
            rect = (int(rule.get("x0")), int(rule.get("y0")),
                    int(rule.get("x1")), int(rule.get("y1")))
            cells = _rect_cells(rect)
            if any(not _in_bounds(x, y) for (x, y) in cells):
                reasons.append(
                    f"exclusion zone {rect} exceeds the "
                    f"{width}x{height} grid")
            exclusion_cells.update(cells)
        elif kind == "symmetry":
            axis = rule.get("axis")
            if axis in ("vertical", "both") and width == 1:
                reasons.append(
                    "vertical symmetry forced on a 1-wide grid is vacuous")
            if axis in ("horizontal", "both") and height == 1:
                reasons.append(
                    "horizontal symmetry forced on a 1-high grid is vacuous")
        elif kind in ("adjacency_ban", "adjacency_require"):
            key = (rule.get("first"), rule.get("second"),
                   rule.get("radius"), rule.get("direction"))
            opposite = ("adjacency_require" if kind == "adjacency_ban"
                        else "adjacency_ban",) + key
            if opposite in adjacency_pairs:
                reasons.append(
                    f"adjacency on {key} is both banned and required")
            adjacency_pairs.add((kind,) + key)
        elif kind == "tiling":
            px, py = int(rule.get("period_x")), int(rule.get("period_y"))
            if px < 1 or py < 1:
                reasons.append(
                    f"tiling period ({px}, {py}) must be positive")
            elif px >= width and py >= height:
                reasons.append(
                    f"tiling period ({px}, {py}) has no shifted partner "
                    f"cell on a {width}x{height} grid and is vacuous")
        elif kind == "construction":
            cells = _pyramid_cells(int(rule.get("apex_x")),
                                   int(rule.get("apex_y")),
                                   int(rule.get("rows")))
            if any(not _in_bounds(x, y) for (x, y) in cells):
                reasons.append(
                    f"pyramid apex ({rule.get('apex_x')}, "
                    f"{rule.get('apex_y')}) rows {rule.get('rows')} "
                    f"exceeds the {width}x{height} grid")

    # Disjoint exact counts must fit in the grid together: two
    # counts on the same target with different values are disjoint.
    for (key_a, n_a), (key_b, n_b) in itertools.combinations(exact_counts, 2):
        if key_a[0] == key_b[0] and key_a[1] != key_b[1] \
                and n_a + n_b > n_cells:
            reasons.append(
                f"disjoint exact counts {n_a} + {n_b} exceed {n_cells} cells")

    # Any exact count must fit outside the exclusion zones, and so
    # must any equal division total.
    free_cells = n_cells - len(exclusion_cells)
    for _, n in exact_counts:
        if n > free_cells:
            reasons.append(
                f"exact count {n} cannot fit in {free_cells} cells "
                f"outside the exclusion zones")
    for rule in rules:
        if rule.kind == "equal_division":
            total = int(rule.get("each")) * len(rule.get("values").split(","))
            if total > free_cells:
                reasons.append(
                    f"equal division total {total} cannot fit in "
                    f"{free_cells} cells outside the exclusion zones")

    # Position demands inside an exclusion zone.
    for (x, y), want in positions.items():
        if (x, y) in exclusion_cells:
            reasons.append(
                f"position ({x}, {y}) demands {want} inside an exclusion zone")
    return reasons


def _mentioned_pairs(rule: Rule, alphabet: Sequence[str],
                     colors: Sequence[str]) -> List[Tuple[str, str]]:
    """(colour, symbol) pairs a rule mentions, for the witness
    search's candidate values."""
    pairs: List[Tuple[str, str]] = []
    kind = rule.kind
    if kind in ("count", "percentage"):
        target, value = rule.get("target"), rule.get("value")
        if target == "color":
            pairs.extend((value, s) for s in alphabet)
        else:
            pairs.extend((c, value) for c in colors)
    elif kind == "mixed":
        target = rule.get("target")
        for value in (rule.get("value1"), rule.get("value2")):
            if target == "color":
                pairs.extend((value, s) for s in alphabet)
            else:
                pairs.extend((c, value) for c in colors)
    elif kind == "equal_division":
        target = rule.get("target")
        for value in rule.get("values").split(","):
            if target == "color":
                pairs.extend((value, s) for s in alphabet)
            else:
                pairs.extend((c, value) for c in colors)
    elif kind in ("adjacency_ban", "adjacency_require"):
        for side in (rule.get("first"), rule.get("second")):
            skind, _, value = side.partition(":")
            if skind == "color":
                pairs.extend((value, s) for s in alphabet)
            else:
                pairs.extend((c, value) for c in colors)
    elif kind == "position":
        pairs.append((rule.get("color"), rule.get("symbol")))
    return pairs


def _candidate_values(rules: Sequence[Rule], alphabet: Sequence[str],
                      colors: Sequence[str]) -> List[Optional[Tuple[str, str]]]:
    """Candidate cell values for the witness search: empty, plus
    every (colour, symbol) pair a rule mentions, plus one
    representative pair for unconstrained content. Deterministic
    order: empty first, then mentioned pairs sorted, then the
    representative."""
    values = set()
    for rule in rules:
        values.update(_mentioned_pairs(rule, alphabet, colors))
    ordered: List[Optional[Tuple[str, str]]] = [None]
    ordered.extend(sorted(values))
    rep = (colors[0], alphabet[0]) if colors and alphabet else None
    if rep is not None and rep not in values:
        ordered.append(rep)
    return ordered


def _partial_ok(assignment: Dict[Tuple[int, int], Optional[Tuple[str, str]]],
                rules: Sequence[Rule], width: int, height: int,
                n_cells: int) -> bool:
    """True iff the partial assignment cannot already be ruled out.
    Only checks that are monotone in the assignment (a violation
    now can never be repaired by filling more cells). Percentage
    and mixed rules are NOT pruned here -- their required count
    depends on the final total, so they are checked only on
    complete drawings; skipping them keeps the search sound, only
    slower."""
    filled = {pos: val for pos, val in assignment.items() if val is not None}
    n_assigned = len(assignment)
    n_remaining = n_cells - n_assigned

    def _block_at(pos):
        if pos not in assignment:
            return "unassigned"
        val = assignment[pos]
        if val is None:
            return None
        color, symbol = val
        return Block(x=pos[0], y=pos[1], color=color, symbol=symbol)

    for rule in rules:
        kind = rule.kind
        if kind == "position":
            pos = (int(rule.get("x")), int(rule.get("y")))
            if pos in assignment:
                block = _block_at(pos)
                if block is None or block.color != rule.get("color") \
                        or block.symbol != rule.get("symbol"):
                    return False
        elif kind == "exclusion":
            for pos in _rect_cells((int(rule.get("x0")), int(rule.get("y0")),
                                    int(rule.get("x1")), int(rule.get("y1")))):
                if pos in assignment and assignment[pos] is not None:
                    return False
        elif kind == "count":
            observed = 0
            for pos, val in filled.items():
                if val is None:
                    continue
                block = Block(x=pos[0], y=pos[1], color=val[0], symbol=val[1])
                if _pick(block, rule.get("target")) == rule.get("value"):
                    observed += 1
            n = int(rule.get("n"))
            op = rule.get("op")
            if op == "==":
                if observed > n or observed + n_remaining < n:
                    return False
            elif op == "<=":
                if observed > n:
                    return False
            elif op == ">=":
                if observed + n_remaining < n:
                    return False
        elif kind == "equal_division":
            target = rule.get("target")
            values = rule.get("values").split(",")
            each = int(rule.get("each"))
            counts = {v: 0 for v in values}
            for pos, val in filled.items():
                if val is None:
                    continue
                block = Block(x=pos[0], y=pos[1], color=val[0], symbol=val[1])
                if _pick(block, target) in counts:
                    counts[_pick(block, target)] += 1
            if any(c > each for c in counts.values()):
                return False
            total = len(values) * each
            if sum(counts.values()) + n_remaining < total:
                return False
            if len(filled) + n_remaining < total:
                return False
        elif kind == "adjacency_ban":
            for pos, val in filled.items():
                block = Block(x=pos[0], y=pos[1], color=val[0], symbol=val[1])
                if not _matches_side(rule.get("first"), block):
                    continue
                for (cx, cy) in _cells_in_direction(
                        width, height, pos[0], pos[1],
                        int(rule.get("radius")), rule.get("direction")):
                    if (cx, cy) == pos:
                        continue
                    if (cx, cy) in assignment and assignment[(cx, cy)] is not None:
                        nb = Block(x=cx, y=cy,
                                   color=assignment[(cx, cy)][0],
                                   symbol=assignment[(cx, cy)][1])
                        if _matches_side(rule.get("second"), nb):
                            return False
        elif kind == "symmetry":
            axis = rule.get("axis")
            axes = ("vertical", "horizontal") if axis == "both" else (axis,)
            for pos, val in filled.items():
                for ax in axes:
                    if ax == "vertical":
                        mirror = (width - 1 - pos[0], pos[1])
                    else:
                        mirror = (pos[0], height - 1 - pos[1])
                    if mirror in assignment and assignment[mirror] != val:
                        return False
        elif kind == "tiling":
            px, py = int(rule.get("period_x")), int(rule.get("period_y"))
            for (ox, oy) in ((px, 0), (0, py), (px, py)):
                for pos, val in filled.items():
                    other = (pos[0] + ox, pos[1] + oy)
                    if other in assignment and assignment[other] != val:
                        return False
        elif kind == "construction":
            for pos in _pyramid_cells(int(rule.get("apex_x")),
                                      int(rule.get("apex_y")),
                                      int(rule.get("rows"))):
                if pos in assignment and assignment[pos] is None:
                    return False
    return True


def find_witness(rules: Sequence[Any], width: int, height: int,
                 alphabet: Sequence[str], colors: Sequence[str],
                 budget: int = 200000) -> Optional[Drawing]:
    """Bounded backtracking search for a drawing satisfying every
    rule. Returns the witness, or None if the search space was
    exhausted without finding one (proven unsatisfiable within the
    candidate values). Raises FeasibilityUnproven if the node
    budget runs out first. Deterministic: fixed cell order, fixed
    value order."""
    rules = [_coerce_rule(r) for r in rules]
    values = _candidate_values(rules, alphabet, colors)
    cells = [(x, y) for y in range(height) for x in range(width)]
    n_cells = len(cells)
    assignment: Dict[Tuple[int, int], Optional[Tuple[str, str]]] = {}
    nodes = [0]

    def _build() -> Drawing:
        filled = [Block(x=x, y=y, color=val[0], symbol=val[1])
                  for (x, y), val in assignment.items() if val is not None]
        return Drawing.from_cells(width, height, filled)

    def _search(i: int) -> Optional[Drawing]:
        nodes[0] += 1
        if nodes[0] > budget:
            raise FeasibilityUnproven(
                f"witness search exceeded the budget of {budget} nodes")
        if i == n_cells:
            drawing = _build()
            if all(check_rule(rule, drawing).satisfied for rule in rules):
                return drawing
            return None
        pos = cells[i]
        for val in values:
            assignment[pos] = val
            if _partial_ok(assignment, rules, width, height, n_cells):
                found = _search(i + 1)
                if found is not None:
                    return found
            del assignment[pos]
        return None

    return _search(0)


def validate_rule_set(rules: Sequence[Any], width: int, height: int,
                      alphabet: Sequence[str], colors: Sequence[str],
                      witness: Optional[Drawing] = None,
                      budget: int = 200000) -> FeasibilityReport:
    """Check a rule set against the drawing bounds at generation
    time. Raises InfeasibleRuleSet on a proven contradiction (or a
    supplied witness that violates the rules), FeasibilityUnproven
    when the search cannot settle the question. Returns a report
    with a proven witness otherwise. A rule set that fails here
    must never be issued as a task."""
    rules = [_coerce_rule(r) for r in rules]
    if not rules:
        raise InfeasibleRuleSet("a task needs at least one rule")
    if width <= 0 or height <= 0:
        raise InfeasibleRuleSet(
            f"drawing bounds must be positive, got {width}x{height}")
    if not alphabet or not colors:
        raise InfeasibleRuleSet("alphabet and colours must be non-empty")
    for rule in rules:
        get_rule_class(rule.kind)  # raises UnknownRuleKind if unregistered
    reasons = _static_feasibility(rules, width, height, alphabet, colors)
    if reasons:
        raise InfeasibleRuleSet("; ".join(reasons))
    if witness is not None:
        if witness.width != width or witness.height != height:
            raise InfeasibleRuleSet(
                f"witness is {witness.width}x{witness.height}, "
                f"bounds are {width}x{height}")
        results = check_rules(rules, witness)
        bad = [r for r in results if not r.satisfied]
        if bad:
            raise InfeasibleRuleSet(
                "supplied witness violates: " + "; ".join(
                    f"{r.rule_id}: {r.evidence}" for r in bad))
        return FeasibilityReport(feasible=True, proven=True,
                                 witness=witness, reasons=())
    found = find_witness(rules, width, height, alphabet, colors,
                         budget=budget)
    if found is None:
        raise InfeasibleRuleSet(
            "no drawing satisfies the rule set within the bounds")
    return FeasibilityReport(feasible=True, proven=True,
                             witness=found, reasons=())
