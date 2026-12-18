"""Shared task model: the one model both engines agree on.

A ``Task`` is a drawing + the general rules that make it + its
ideal solutions, generated together:

* ``ideal`` -- the economical ideal drawing, constructed by the
  drawing engine. It is the generator's own constructed witness.
* ``description`` -- the canonical minimal text for the task,
  produced by the text engine. It describes the drawing exactly
  and states the general rules that make the shape.
* ``prompt`` -- the full-precision human-readable text sent to a
  model: same content as ``description``, in sentences.
* ``unique`` -- whether the rule set admits exactly ONE drawing
  (the ideal). Decided by the engine's uniqueness check
  (``engine/uniqueness.py``): exhaustive enumeration over the
  cell space where feasible, structural pinning where the grid
  is too large to enumerate. A task is issued as UNIQUE only
  when the check proves exactly one solution; otherwise it is
  issued as NON-UNIQUE with the reason recorded in
  ``uniqueness_detail``. Uniqueness is a property of the rules
  + ideal, derived by the engine -- it travels with the task
  in the canonical text (``UNIQUE yes|no`` line) and in
  ``to_dict`` / ``from_dict``, and it is part of task equality.

Rule kinds (the general kinds, not a fixed list of examples --
new kinds are added by extending ``RULE_KINDS`` and its
parameter schema, never by special-casing a shape):

* ``count`` -- exactly / at least / at most ``n`` blocks with a
  given colour or symbol.
* ``percentage`` -- a percentage of all filled blocks with a
  given colour or symbol.
* ``mixed`` -- a count for one colour/symbol plus a percentage
  of the remaining blocks for another.
* ``equal_division`` -- the filled blocks are divided equally
  among the listed colours or symbols.
* ``adjacency_ban`` -- a block of one kind must not sit next to
  a block of another kind, within a radius, in a direction.
* ``adjacency_require`` -- a block of one kind requires a block
  of another kind next to it, within a radius, in a direction.
* ``position`` -- the block at ``(x, y)`` must be a given
  colour and symbol.
* ``symmetry`` -- the drawing mirrors itself on an axis.
* ``tiling`` -- the pattern repeats with a given period.
* ``exclusion`` -- a rectangle of the grid is empty.
* ``construction`` -- a construction shape (e.g. a pyramid)
  with its parameters.

A rule's parameters are a sorted tuple of ``(key, value)`` string
pairs in storage, so a rule has exactly one canonical spelling --
the text engine writes the parameters in the kind's declaration
order (``rule_param_order``) -- and the text engine can serialise
it and parse it back without loss. Values carry no spaces. An
adjacency side is written ``color:red`` or ``symbol:*``. A list
value is comma-separated, e.g. ``red,blue,green``.

This module is pure and deterministic: no I/O, no randomness,
no model calls, no fabricated data.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Tuple

from .blocks import COLORS, LETTERS, SYMBOLS, Block, Drawing, is_valid_token

__all__ = [
    "RULE_KINDS",
    "SHAPE_KINDS",
    "Rule",
    "Task",
    "rule_params",
    "rule_param_order",
    "rule_sort_key",
]

#: General rule kinds. See the module docstring for each kind.
RULE_KINDS: Tuple[str, ...] = (
    "count",
    "percentage",
    "mixed",
    "equal_division",
    "adjacency_ban",
    "adjacency_require",
    "position",
    "symmetry",
    "tiling",
    "exclusion",
    "construction",
)

#: Shape families the drawing engine can generate. The family is
#: a parameter of generation, never a fixed list of tasks: any
#: size and any family may be requested, and ``irregular`` covers
#: extreme random irregular shapes.
SHAPE_KINDS: Tuple[str, ...] = (
    "rectangle_solid",
    "rectangle_hollow",
    "pyramid",
    "cross",
    "line",
    "l_shape",
    "ring",
    "irregular",
    "checker",
    "diagonal",
)

#: Required parameter keys per rule kind. ``op`` is one of
#: ``==``, ``>=``, ``<=``. ``direction`` is ``any``, ``left`` or
#: ``right``. ``axis`` is ``vertical``, ``horizontal`` or ``both``.
_RULE_PARAMS: Dict[str, Tuple[str, ...]] = {
    "count": ("target", "value", "n", "op"),
    "percentage": ("target", "value", "p", "op"),
    "mixed": ("target", "value1", "n1", "value2", "p2"),
    "equal_division": ("target", "values", "each"),
    "adjacency_ban": ("first", "second", "direction", "radius"),
    "adjacency_require": ("first", "second", "direction", "radius"),
    "position": ("x", "y", "color", "symbol"),
    "symmetry": ("axis",),
    "tiling": ("period_x", "period_y"),
    "exclusion": ("x0", "y0", "x1", "y1"),
    "construction": ("shape", "apex_x", "apex_y", "rows"),
}


def rule_param_order(kind: str) -> Tuple[str, ...]:
    """The canonical spelling order of a kind's parameters (the
    order the text engine writes them in). Storage is sorted;
    spelling follows this order."""
    if kind not in _RULE_PARAMS:
        raise ValueError(f"unknown rule kind {kind!r}")
    return _RULE_PARAMS[kind]


def rule_params(kind: str, **values: str) -> Tuple[Tuple[str, str], ...]:
    """Build the canonical parameter tuple for a rule of ``kind``.

    Keys are stored sorted; exactly the required keys must be
    given, no more and no fewer. Values are strings with no
    spaces. Raises ValueError otherwise.
    """
    if kind not in _RULE_PARAMS:
        raise ValueError(f"unknown rule kind {kind!r}")
    required = _RULE_PARAMS[kind]
    if tuple(sorted(values)) != tuple(sorted(required)):
        raise ValueError(
            f"rule kind {kind!r} needs exactly parameters {required}, "
            f"got {tuple(sorted(values))}")
    for key, value in values.items():
        if not isinstance(value, str) or value == "" \
                or any(ch.isspace() for ch in value):
            raise ValueError(f"rule parameter {key}={value!r} is not a plain token")
    return tuple(sorted(values.items()))


def rule_sort_key(rule: "Rule") -> Tuple[str, Tuple[Tuple[str, str], ...]]:
    """The one canonical ordering of rules, used by the task
    model and by both engines: by kind, then by parameters.
    A task stores its rules in this order, so a rule list
    parsed back from text is the same list."""
    return (rule.kind, rule.params)


@dataclass(frozen=True)
class Rule:
    """One general, machine-checkable rule of a task.

    ``params`` is the canonical sorted tuple built by
    :func:`rule_params`. Two rules are equal iff kind and params
    are equal, so a rule parsed back from text is the same rule.
    """

    kind: str
    params: Tuple[Tuple[str, str], ...] = ()

    def __post_init__(self) -> None:
        if self.kind not in RULE_KINDS:
            raise ValueError(f"unknown rule kind {self.kind!r}")
        expected = rule_params(self.kind, **dict(self.params))
        if expected != tuple(sorted(self.params)):
            raise ValueError(f"rule params are not canonical for kind {self.kind!r}")
        # Normalise storage to the sorted order, so two rules
        # with the same content are always equal however they
        # were built.
        object.__setattr__(self, "params", tuple(sorted(self.params)))

    def get(self, key: str) -> str:
        """The value of one parameter. Raises KeyError if absent."""
        for k, v in self.params:
            if k == key:
                return v
        raise KeyError(f"rule {self.kind!r} has no parameter {key!r}")

    def to_dict(self) -> Dict[str, object]:
        return {"kind": self.kind, "params": dict(self.params)}

    @classmethod
    def from_dict(cls, data: Dict[str, object]) -> "Rule":
        params = data["params"]  # type: ignore[assignment]
        return cls(kind=str(data["kind"]),
                   params=tuple(sorted((str(k), str(v)) for k, v in params.items())))


@dataclass
class Task:
    """One generated task: drawing + rules + ideal solutions.

    ``ideal`` is the generator's own constructed witness drawing.
    ``description`` is the canonical text (text engine) and
    ``prompt`` the full-precision text sent to a model; both are
    filled in by the text engine, and both describe the same task.
    ``allowed_symbols`` / ``allowed_colors`` are the alphabets the
    task draws from. ``symbol_mode`` is ``"constrained"`` (only the
    allowed symbols may be used) or ``"unconstrained"`` (any symbol
    may be used). ``seed`` is the seed the task was generated from;
    the same seed reproduces the same task.

    ``unique`` records the engine's uniqueness verdict for the
    rule set: True only when the uniqueness check proved exactly
    one satisfying drawing (the ideal). ``uniqueness_method``
    names how that was decided (e.g. ``"exhaustive"`` with the
    check's node count and timing, or ``"unproven"``), and
    ``uniqueness_detail`` carries the reason -- for a unique task
    the check's evidence, for a non-unique task why it is not
    unique (a second solution found, the discriminator budget
    spent, or the exhaustive check infeasible at this size).
    ``position_rule_fraction`` is the share of the rule set that
    is per-cell ``position`` rules: the pinning ratio. Uniqueness
    must come from interacting global rules, so position rules
    are kept a minority of the rule set.
    ``global_only_unique`` is True when the task stays unique
    even with every ``position`` rule removed -- the proof that
    the pinning comes from the global rules, not the positions.

    Task equality is about the task, not its provenance text:
    two tasks are equal iff they have the same id, seed, size,
    shape, mode, alphabets, rules, ideal drawing and uniqueness
    verdict. The description and prompt are derived text, so
    they are compared separately by the round-trip check, not
    by ``==``. The method/detail strings are provenance, not
    identity, and are excluded from ``==``.
    """

    task_id: str
    seed: int
    width: int
    height: int
    shape_kind: str
    symbol_mode: str
    allowed_symbols: Tuple[str, ...]
    allowed_colors: Tuple[str, ...]
    rules: Tuple[Rule, ...]
    ideal: Drawing
    description: str = ""
    prompt: str = ""
    unique: bool = False
    uniqueness_method: str = ""
    uniqueness_detail: str = ""
    position_rule_fraction: float = 0.0
    global_only_unique: bool = False

    def __post_init__(self) -> None:
        # Canonical rule order: a task parsed back from its
        # description must carry the same rule list, so the
        # order is fixed here, not left to generation order.
        self.rules = tuple(sorted(self.rules, key=rule_sort_key))
        if self.shape_kind not in SHAPE_KINDS:
            raise ValueError(f"unknown shape kind {self.shape_kind!r}")
        if self.symbol_mode not in ("constrained", "unconstrained"):
            raise ValueError(f"unknown symbol mode {self.symbol_mode!r}")
        if not isinstance(self.seed, int) or isinstance(self.seed, bool) \
                or self.seed < 0:
            raise ValueError(f"seed must be a non-negative integer, got {self.seed!r}")
        if self.width <= 0 or self.height <= 0:
            raise ValueError(f"grid size must be positive, got {self.width}x{self.height}")
        if self.ideal.width != self.width or self.ideal.height != self.height:
            raise ValueError("ideal drawing does not match the task grid size")
        if self.ideal.n_filled < 1:
            raise ValueError("a task's ideal drawing must not be empty")
        for token in list(self.allowed_symbols) + list(self.allowed_colors):
            if not is_valid_token(token):
                raise ValueError(f"invalid alphabet token {token!r}")
        for rule in self.rules:
            if not isinstance(rule, Rule):
                raise ValueError(f"task rules must be Rules, got {rule!r}")

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Task):
            return NotImplemented
        return (
            self.task_id == other.task_id
            and self.seed == other.seed
            and self.width == other.width
            and self.height == other.height
            and self.shape_kind == other.shape_kind
            and self.symbol_mode == other.symbol_mode
            and self.allowed_symbols == other.allowed_symbols
            and self.allowed_colors == other.allowed_colors
            and self.rules == other.rules
            and self.ideal == other.ideal
            and self.unique == other.unique
        )

    __hash__ = None  # unhashable: rules and ideal carry tuples of objects.

    @property
    def n_rules(self) -> int:
        return len(self.rules)

    @property
    def ideal_drawing(self) -> Drawing:
        """The ideal drawing, under the name the verifier reads."""
        return self.ideal

    @property
    def ideal_text(self) -> str:
        """The ideal text for the READ direction: the canonical
        description. Held by the engine, never shown to the model
        as a WRITE input."""
        return self.description

    @property
    def alphabet(self) -> Tuple[str, ...]:
        """The task's real symbol alphabet (what the verifier must
        read, not a subset derived from the drawing)."""
        return self.allowed_symbols

    @property
    def colors(self) -> Tuple[str, ...]:
        """The task's real colour alphabet."""
        return self.allowed_colors

    def to_dict(self) -> Dict[str, object]:
        return {
            "task_id": self.task_id,
            "seed": self.seed,
            "width": self.width,
            "height": self.height,
            "shape_kind": self.shape_kind,
            "symbol_mode": self.symbol_mode,
            "allowed_symbols": list(self.allowed_symbols),
            "allowed_colors": list(self.allowed_colors),
            "rules": [r.to_dict() for r in self.rules],
            "ideal": self.ideal.to_dict(),
            "description": self.description,
            "prompt": self.prompt,
            "unique": self.unique,
            "uniqueness_method": self.uniqueness_method,
            "uniqueness_detail": self.uniqueness_detail,
            "position_rule_fraction": self.position_rule_fraction,
            "global_only_unique": self.global_only_unique,
        }

    @classmethod
    def from_dict(cls, data: Dict[str, object]) -> "Task":
        return cls(
            task_id=str(data["task_id"]),
            seed=int(data["seed"]),  # type: ignore[arg-type]
            width=int(data["width"]),  # type: ignore[arg-type]
            height=int(data["height"]),  # type: ignore[arg-type]
            shape_kind=str(data["shape_kind"]),
            symbol_mode=str(data["symbol_mode"]),
            allowed_symbols=tuple(str(s) for s in data["allowed_symbols"]),  # type: ignore[arg-type]
            allowed_colors=tuple(str(c) for c in data["allowed_colors"]),  # type: ignore[arg-type]
            rules=tuple(Rule.from_dict(r) for r in data["rules"]),  # type: ignore[arg-type]
            ideal=Drawing.from_dict(data["ideal"]),  # type: ignore[arg-type]
            description=str(data.get("description", "")),
            prompt=str(data.get("prompt", "")),
            unique=bool(data.get("unique", False)),
            uniqueness_method=str(data.get("uniqueness_method", "")),
            uniqueness_detail=str(data.get("uniqueness_detail", "")),
            position_rule_fraction=float(data.get("position_rule_fraction", 0.0)),
            global_only_unique=bool(data.get("global_only_unique", False)),
        )
