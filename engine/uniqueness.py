"""Engineered-rules uniqueness: GENERATE -> CHECK -> ADD RULE.

This module answers the question "does this rule set admit exactly
one drawing?" and, when it does not, engineers the rule set toward
uniqueness -- the Dec 9 instruction (later words win): one single
correct solution, reached by adding discriminating rules that
admit the ideal and exclude the other solution, never by spelling
out every cell.

How the check works (``count_solutions``):

* The search is exhaustive backtracking over the cell space, with
  pruning, capped at 2 solutions: finding a second solution is
  enough to say "not unique", and proving uniqueness means
  exhausting the space. A NODE budget bounds the search;
  exceeding it returns "unproven", never a guess.

DETERMINISM (Round 6): the search and the loop are bounded by
NODE budgets only -- never by wall-clock time. Round 5 proved
the failure mode live: ``generate_task(seed=317)`` issued 5
rules with ~zero time budgets and 19 rules with huge ones
(same seed, same task id family) -- the wall-clock budgets
decided the OUTPUT, so a fixed seed did not reproduce the same
task across processes or under load. The ``time_budget_s`` /
``loop_time_budget_s`` parameters are still accepted (call
compatibility: tests and the training builder pass them) but
they NEVER cut a search or end the loop; the ``seconds`` fields
in the reports still measure elapsed wall time, as reporting
only. A fixed seed now reproduces the same task: every decision
in this module is a function of the inputs and the node budgets
alone.
* Symmetry rules collapse cells into equivalence classes (a
  symmetry forces the mirror cell to hold the same block, and an
  empty cell's mirror to be empty), so one variable stands for a
  whole mirror orbit. Tiling is pairwise (a filled cell's shifted
  partner must repeat it; empty cells are unconstrained), so it is
  enforced by pruning, not classes.
* The per-cell domain is NOT the full alphabet. A rule can only
  observe a drawing through the values it mentions (a count of
  ``color:red``, an adjacency side ``symbol:*``, a position's exact
  pair) plus filled-vs-empty and equality between cells. So the
  domain is: empty, plus the cross product of {mentioned colours,
  one representative unmentioned colour} x {mentioned symbols, one
  representative unmentioned symbol}. Every real drawing maps to
  a domain drawing with identical rule behaviour, so if two real
  solutions exist, two domain solutions exist -- EXCEPT that two
  real drawings differing only in unmentioned attributes collapse
  to one domain drawing. That case is caught separately by the
  freedom analysis (``_freedom_witness``): if the ideal holds an
  unmentioned colour/symbol and at least two unmentioned values
  exist for it, swapping to another unmentioned value on the
  whole freedom orbit (``_freedom_orbit``: the closure under
  mirror orbits and filled tiling partners, which must change
  together or symmetry/tiling break) gives a second real
  solution. The counter is therefore sound for the
  "exactly one real drawing?" question, and it is cross-checked
  against a naive full-alphabet brute-force enumerator in the
  tests (``tests/test_uniqueness.py``).
* The leaf check is the ONE rule checker (``engine.rules``), so
  the counter and the verifier cannot disagree about what a rule
  means. Partial pruning only ever removes assignments that
  cannot be completed (every prune is monotone-safe); percentage
  and mixed rules use loose over-approximating bounds, so they
  never prune a completable assignment.

Unconstrained mode (``enforce_uniqueness_expanded``): the prompt
says any symbol may be used and the scorer accepts any symbol,
so uniqueness over the finite palette alone would be a false
claim (adversarial witness, 2026-12-18: swapping the ideal's
``D`` for a novel ``§`` satisfied every rule). The expanded
check therefore runs over the palette plus every symbol the
rules mention plus ONE fresh symbol mentioned by no rule. That
one representative decides the whole infinite domain: mapping
every symbol outside the expanded alphabet to the fresh
representative preserves satisfaction of every rule kind
(mentioned values are fixed, filled/empty and block equality
are preserved), so a second solution over all symbols would map
to a second solution in the expanded domain -- and the ideal,
which never uses the representative, would have to equal it,
contradiction. Discriminators added by the expanded loop are
forbidden from mentioning the representative; otherwise it
would stop being fresh and the next novel symbol could slip
through.

How the loop works (``enforce_uniqueness``):

* Count. If exactly 1, the task is UNIQUE.
* If 2, take the second solution, find a discriminating rule that
  holds on the ideal and fails on the other solution, add it, and
  count again. Candidates are ranked: structural rules
  (symmetry / tiling / construction) first, then whole-multiset
  rules (equal division), then counts / percentages / mixed,
  then adjacency, then exclusion, and per-cell ``position`` rules
  LAST. A ``position`` rule is only ever added when no global
  rule discriminates the pair.
* Repeat until unique or the addition budget is spent; then the
  task is labelled NON-UNIQUE with the reason (second solution
  found and no discriminator, budget spent, or check unproven).
  A non-unique task is never issued as unique.

Pinning ratio: uniqueness must come from the INTERACTION of
individually loose global constraints, not from spelling out
every cell. Two measures are reported per task:

* ``position_rule_fraction`` -- the share of the rule set that is
  per-cell ``position`` rules. Position rules are kept a minority
  of the rule set (fraction < 0.5).
* ``global_only_unique`` -- True when the task stays unique even
  with every ``position`` rule removed: the proof that the
  pinning comes from the global rules, not the positions.

Difficulty floor (``difficulty_floor_ok``): minimum task
strength, measured, not asserted. A task is strong enough only
when it has at least 2 rules, at least 3 filled cells, and NO
one-cell neighbour of the ideal (recolour, re-symbol, remove a
cell, add a cell) scores 1.0. For a unique task this follows
from uniqueness; for a non-unique task it is checked directly.

Scale limits: exhaustive checking is exponential. The measured
boundary (sizes, timings) is reported by the build note's sweep,
not claimed here. For grids where the check is infeasible the
task is labelled non-unique with the reason, unless structural
pinning (tiling / symmetry collapsing the space to few classes)
lets the counter finish.

This module is pure and deterministic: no I/O, no randomness,
no model calls, no fabricated data.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .blocks import Block, Drawing
from .program import Rule, rule_params
from .rules import (
    check_rule,
    check_rules,
    percent_to_count,
    rule_identity,
    _cells_in_direction,
    _pyramid_cells,
    _rect_cells,
)

__all__ = [
    "MIN_RULES",
    "MIN_FILLED_CELLS",
    "MAX_DISCRIMINATORS",
    "DEFAULT_NODE_BUDGET",
    "DEFAULT_TIME_BUDGET_S",
    "CONFIRMED_UNIQUENESS_METHODS",
    "is_confirmed",
    "filter_confirmed",
    "CountOutcome",
    "UniquenessReport",
    "count_solutions",
    "check_uniqueness",
    "check_uniqueness_expanded",
    "find_discriminator",
    "find_discriminators",
    "enforce_uniqueness",
    "enforce_uniqueness_expanded",
    "fresh_novel_symbol",
    "expanded_alphabet",
    "rule_mentions_symbol",
    "position_rule_fraction",
    "position_add_allowed",
    "difficulty_floor_ok",
    "one_cell_mutants",
]

#: Minimum task strength: at least this many rules, at least this
#: many filled cells. No 1-2 cell tasks, no single-rule tasks.
MIN_RULES = 2
MIN_FILLED_CELLS = 3

#: How many discriminating rules the loop may add before giving
#: up and labelling the task non-unique.
#: Maximum discriminator rules the uniqueness loop may add.
#: Measured: on loose 5x5 tasks the count roughly halves every
#: 2 rounds (5000+ -> 4380 -> 2320 -> 1340 -> 1273 -> 735 over
#: 5 measured-choice rounds), so 8 rounds was far too small and
#: 12 still short; 20 rounds converges typical 5x5 tasks (seed
#: 100: unique after 14 added, 7.1s; seed 101: after 7, 2.0s).
#: Tasks that still do not converge are labelled NON-UNIQUE,
#: never issued as unique.
MAX_DISCRIMINATORS = 20

#: Default budgets for one uniqueness count. Only the NODE
#: budget binds (Round 6 determinism): ``DEFAULT_TIME_BUDGET_S``
#: is kept as the default value of the accepted-but-ignored
#: ``time_budget_s`` parameter (call compatibility), and never
#: cuts a search.
DEFAULT_NODE_BUDGET = 100000
DEFAULT_TIME_BUDGET_S = 10.0

#: Density-probe budgets for ranking discriminator candidates.
#: The probe counts solutions with a candidate added, but the
#: cap is effectively infinite and the NODE budget is what binds:
#: the count is the number of solutions found in the first
#: ``_SCORE_NODE_BUDGET`` nodes of the (ideal-first) search --
#: a density proxy for how much of the solution space the
#: candidate leaves. A capped exact count cannot rank candidates
#: on loose rule sets: every candidate leaves far more than any
#: affordable cap, so all tie at the cap (measured: all scored
#: 32 at cap 32 while true counts were in the thousands, and
#: the loop then picked by rank alone and converged in 16+
#: rounds or not at all). The density probe differentiates
#: them at bounded cost, because solutions near the ideal are
#: found fast and the probe measures exactly that neighbourhood.
#: Lower probe count = stronger cut. An exact small count (the
#: search exhausted below the node budget) still ranks first,
#: and a probe that finds 0 or 1 is the best possible outcome.
#: (Round 6: the old ``_SCORE_TIME_BUDGET_S`` is gone -- the
#: probe is bounded by its node budget alone, like every other
#: search in this module.)
_SCORE_CAP = 10 ** 9
_SCORE_NODE_BUDGET = 800


# ---------------------------------------------------------------------------
# Reports
# ---------------------------------------------------------------------------


@dataclass
class CountOutcome:
    """Result of :func:`count_solutions`.

    ``count`` is capped at ``cap`` (2 by default): a count of 2
    means "at least 2". ``solutions`` holds up to ``cap`` distinct
    satisfying drawings. ``exhausted`` is True only when the whole
    search space was visited within budget -- a count from an
    unexhausted search is a lower bound, never a verdict.
    """

    count: int
    solutions: List[Drawing] = field(default_factory=list)
    nodes: int = 0
    seconds: float = 0.0
    exhausted: bool = False


@dataclass
class UniquenessReport:
    """Result of :func:`check_uniqueness` / :func:`enforce_uniqueness`.

    ``unique`` is True only when the check proved exactly one
    satisfying drawing. ``method`` names how that was decided:
    ``"exhaustive"`` (the counter exhausted the space),
    ``"propagation"`` (deterministic forced propagation proved
    it -- see :mod:`engine.propagate`), ``"unproven"`` (a budget
    ran out), or ``"not-unique"``.
    ``detail`` is the human-readable reason / evidence.
    ``second_solution`` is a concrete second satisfying drawing
    when one was found, else None. ``n_added`` counts the
    discriminating rules the loop added. ``nodes`` / ``seconds``
    are the total search cost across the loop's counts (for a
    propagation proof, ``nodes`` is the propagation step count).
    """

    unique: bool
    method: str
    detail: str
    second_solution: Optional[Drawing] = None
    n_added: int = 0
    nodes: int = 0
    seconds: float = 0.0
    position_rule_fraction: float = 0.0
    global_only_unique: bool = False


# ---------------------------------------------------------------------------
# Mentioned values and the reduced domain
# ---------------------------------------------------------------------------


def _mentioned_values(rules: Sequence[Rule], alphabet: Sequence[str],
                      colors: Sequence[str]) -> Tuple[set, set, Optional[str], Optional[str]]:
    """Colours and symbols any rule mentions, plus one
    representative unmentioned colour / symbol (or None when every
    value is mentioned)."""
    mentioned_colors: set = set()
    mentioned_symbols: set = set()
    for rule in rules:
        kind = rule.kind
        if kind in ("count", "percentage"):
            if rule.get("target") == "color":
                mentioned_colors.add(rule.get("value"))
            else:
                mentioned_symbols.add(rule.get("value"))
        elif kind == "mixed":
            target = rule.get("target")
            for value in (rule.get("value1"), rule.get("value2")):
                if target == "color":
                    mentioned_colors.add(value)
                else:
                    mentioned_symbols.add(value)
        elif kind == "equal_division":
            target = rule.get("target")
            for value in rule.get("values").split(","):
                if target == "color":
                    mentioned_colors.add(value)
                else:
                    mentioned_symbols.add(value)
        elif kind in ("adjacency_ban", "adjacency_require"):
            for side in (rule.get("first"), rule.get("second")):
                skind, _, value = side.partition(":")
                if skind == "color":
                    mentioned_colors.add(value)
                else:
                    mentioned_symbols.add(value)
        elif kind == "position":
            mentioned_colors.add(rule.get("color"))
            mentioned_symbols.add(rule.get("symbol"))
    other_color = next((c for c in colors if c not in mentioned_colors), None)
    other_symbol = next((s for s in alphabet if s not in mentioned_symbols), None)
    return mentioned_colors, mentioned_symbols, other_color, other_symbol


def _domain_pairs(rules: Sequence[Rule], alphabet: Sequence[str],
                  colors: Sequence[str]) -> Tuple[List[Tuple[str, str]], Optional[str], Optional[str]]:
    """The reduced pair domain: the cross product of {mentioned
    colours, one unmentioned representative} x {mentioned symbols,
    one unmentioned representative}, sorted. See the module
    docstring for why this domain is sound for the uniqueness
    question."""
    mc, ms, other_c, other_s = _mentioned_values(rules, alphabet, colors)
    color_choices = sorted(mc | ({other_c} if other_c is not None else set()))
    symbol_choices = sorted(ms | ({other_s} if other_s is not None else set()))
    pairs = [(c, s) for c in color_choices for s in symbol_choices]
    return pairs, other_c, other_s


# ---------------------------------------------------------------------------
# Symmetry classes
# ---------------------------------------------------------------------------


class _UnionFind:
    def __init__(self, items):
        self.parent = {item: item for item in items}

    def find(self, item):
        parent = self.parent
        while parent[item] != item:
            parent[item] = parent[parent[item]]
            item = parent[item]
        return item

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.parent[rb] = ra


def _symmetry_classes(rules: Sequence[Rule], width: int,
                      height: int) -> List[List[Tuple[int, int]]]:
    """Mirror orbits: cells linked by a symmetry rule must hold
    the same block (and emptiness mirrors too). Returns the
    classes in deterministic order."""
    cells = [(x, y) for y in range(height) for x in range(width)]
    uf = _UnionFind(cells)
    for rule in rules:
        if rule.kind != "symmetry":
            continue
        axis = rule.get("axis")
        axes = ("vertical", "horizontal") if axis == "both" else (axis,)
        for (x, y) in cells:
            for ax in axes:
                if ax == "vertical":
                    uf.union((x, y), (width - 1 - x, y))
                else:
                    uf.union((x, y), (x, height - 1 - y))
    groups: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
    for cell in cells:
        groups.setdefault(uf.find(cell), []).append(cell)
    return sorted((sorted(g) for g in groups.values()),
                  key=lambda g: (len(g), g[0]))


# ---------------------------------------------------------------------------
# The counter
# ---------------------------------------------------------------------------


def count_solutions(rules: Sequence[Any], width: int, height: int,
                    alphabet: Sequence[str], colors: Sequence[str],
                    cap: int = 2,
                    node_budget: int = DEFAULT_NODE_BUDGET,
                    time_budget_s: float = DEFAULT_TIME_BUDGET_S,
                    ideal: Optional[Drawing] = None) -> CountOutcome:
    """Count satisfying drawings, capped at ``cap``.

    Exhaustive backtracking with monotone-safe pruning. Returns
    ``exhausted=False`` when a budget ran out first -- the count
    is then only a lower bound. Raises ValueError on a rule kind
    with no checker. Deterministic: fixed variable order, fixed
    value order -- and bounded by the NODE budget only
    (``time_budget_s`` is accepted for call compatibility but
    never cuts the search; Round 6 determinism, see the module
    docstring).

    ``ideal`` (when given) only orders the search: each class's
    domain tries the ideal's mapped value first, so the search
    reaches a solution (the mapped ideal) immediately instead of
    wandering a huge space that never yields one. This is a pure
    ordering heuristic -- the same space is enumerated, only in
    a better order -- so it cannot change the count, only how
    fast solutions are found.

    Speed notes (measured with cProfile): the hot path is
    integer arithmetic, not dicts. Every cell is a flat index
    (``y * width + x``), every domain value is a small integer
    id (-1 = empty), every (target, value) a pair index, and
    the assignment is a flat list -- so the hot path never
    hashes a tuple and never calls ``Rule.get`` (a linear scan
    over the params tuple): every rule is compiled once into a
    plain tuple. The pairwise check set per class is computed
    once, not rebuilt per node. The incremental counters are
    updated per class, not per cell. Percentage / mixed bounds
    are O(1) by monotonicity (see _partial_ok), not a loop over
    every possible total.
    """
    from .rules import _coerce_rule, get_rule_class

    t0 = time.monotonic()
    rules = [_coerce_rule(r) for r in rules]
    for rule in rules:
        get_rule_class(rule.kind)  # raises UnknownRuleKind if unregistered
    pairs, other_c, other_s = _domain_pairs(rules, alphabet, colors)
    mentioned_colors, mentioned_symbols, _, _ = _mentioned_values(
        rules, alphabet, colors)
    domain_values: List[Optional[Tuple[str, str]]] = pairs + [None]

    # Static value filter: some rules forbid a value EVERYWHERE,
    # so pairs holding it can never appear in a solution and are
    # removed from every class domain before the search starts.
    # Sound: each case follows directly from the rule's meaning
    # (see engine.rules) -- a value that appears in any solution
    # would violate the rule. This matters for speed: on a tight
    # 5x5 rule set the unfiltered domain is ~21 values per class
    # and the search explores ~17 branches per node; removing
    # the forbidden values (e.g. a count==0 colour and a
    # count==0 symbol, or the colours an equal division excludes)
    # cuts the branching by roughly a third. The ideal's mapped
    # value always survives: the ideal satisfies every rule, so
    # it holds no forbidden value.
    forbidden: set = set()
    for rule in rules:
        if rule.kind == "count":
            if rule.get("op") in ("==", "<=") and int(rule.get("n")) == 0:
                forbidden.add((rule.get("target"), rule.get("value")))
        elif rule.kind == "percentage":
            if rule.get("op") in ("==", "<=") and int(rule.get("p")) == 0:
                forbidden.add((rule.get("target"), rule.get("value")))
        elif rule.kind == "mixed":
            if int(rule.get("n1")) == 0:
                forbidden.add((rule.get("target"), rule.get("value1")))
            if int(rule.get("p2")) == 0:
                forbidden.add((rule.get("target"), rule.get("value2")))
        elif rule.kind == "equal_division":
            target = rule.get("target")
            listed = set(rule.get("values").split(","))
            pool = colors if target == "color" else alphabet
            for value in pool:
                if value not in listed:
                    forbidden.add((target, value))
    if forbidden:
        domain_values = [
            v for v in domain_values
            if v is None
            or (("color", v[0]) not in forbidden
                and ("symbol", v[1]) not in forbidden)
        ]

    classes = _symmetry_classes(rules, width, height)
    cell_class = {}
    for i, members in enumerate(classes):
        for cell in members:
            cell_class[cell] = i

    # Fixed values per class: position rules pin a class to one
    # pair; exclusion zones pin a class to empty; pyramid cells
    # forbid empty. A class with contradictory pins has an empty
    # domain (no solution -- cannot happen for a valid task whose
    # ideal satisfies every rule, but the search then correctly
    # returns 0).
    fixed: Dict[int, Optional[Tuple[str, str]]] = {}
    for rule in rules:
        if rule.kind == "position":
            pos = (int(rule.get("x")), int(rule.get("y")))
            want = (rule.get("color"), rule.get("symbol"))
            ci = cell_class[pos]
            if ci in fixed and fixed[ci] != want:
                return CountOutcome(count=0, solutions=[], nodes=0,
                                    seconds=time.monotonic() - t0,
                                    exhausted=True)
            fixed[ci] = want
        elif rule.kind == "exclusion":
            for pos in _rect_cells((int(rule.get("x0")), int(rule.get("y0")),
                                    int(rule.get("x1")), int(rule.get("y1")))):
                if pos not in cell_class:
                    continue
                ci = cell_class[pos]
                if ci in fixed and fixed[ci] is not None:
                    return CountOutcome(count=0, solutions=[], nodes=0,
                                        seconds=time.monotonic() - t0,
                                        exhausted=True)
                fixed[ci] = None
    pyramid_cells = set()
    for rule in rules:
        if rule.kind == "construction":
            pyramid_cells.update(_pyramid_cells(
                int(rule.get("apex_x")), int(rule.get("apex_y")),
                int(rule.get("rows"))))

    class_domain: List[List[Optional[Tuple[str, str]]]] = []
    for i, members in enumerate(classes):
        if i in fixed:
            class_domain.append([fixed[i]])
        else:
            values = list(domain_values)
            if any(cell in pyramid_cells for cell in members):
                values = [v for v in values if v is not None]
            class_domain.append(values)
    if any(not d for d in class_domain):
        return CountOutcome(count=0, solutions=[], nodes=0,
                            seconds=time.monotonic() - t0, exhausted=True)

    # Ideal-first value ordering (see the docstring).
    if ideal is not None:
        for i, members in enumerate(classes):
            block = ideal.at(*members[0])
            if block is None:
                mapped: Optional[Tuple[str, str]] = None
            else:
                mapped = (
                    block.color if block.color in mentioned_colors else other_c,
                    block.symbol if block.symbol in mentioned_symbols else other_s,
                )
            dom = class_domain[i]
            if mapped in dom:
                dom.remove(mapped)
                dom.insert(0, mapped)

    # Variable order: smallest domain first, then largest class,
    # then first cell -- most constrained first.
    order = sorted(range(len(classes)),
                   key=lambda i: (len(class_domain[i]), -len(classes[i]),
                                  classes[i][0]))
    n_vars = len(order)

    # --- Integer encoding for the hot path. ---
    # Cell index: y * width + x. Value id: -1 = empty, 0..N-1 =
    # a (color, symbol) pair. Pair index: an integer id for each
    # (target, value) some rule cares about, for the O(1)
    # incremental counters.
    n_cells = width * height

    def _cell_idx(x: int, y: int) -> int:
        return y * width + x

    # All pairs that appear in any class domain (fixed pairs
    # included, so a position pin is always encodable).
    all_pairs = []
    seen_pairs = set()
    for dom in class_domain:
        for v in dom:
            if v is not None and v not in seen_pairs:
                seen_pairs.add(v)
                all_pairs.append(v)
    pair_to_id = {p: i for i, p in enumerate(all_pairs)}
    val_color = [p[0] for p in all_pairs]
    val_symbol = [p[1] for p in all_pairs]
    class_domain_ids: List[List[int]] = []
    for dom in class_domain:
        class_domain_ids.append([
            -1 if v is None else pair_to_id[v] for v in dom
        ])

    class_cells_idx: List[List[int]] = [
        [_cell_idx(x, y) for (x, y) in members] for members in classes
    ]
    cell_class_idx = [0] * n_cells
    for i, idxs in enumerate(class_cells_idx):
        for idx in idxs:
            cell_class_idx[idx] = i

    # Neighbour index lists per (direction, radius), and tiling
    # partners per cell (union over all tiling rules).
    neigh_by_dr: Dict[Tuple[str, int], List[List[int]]] = {}
    for direction in ("any", "left", "right"):
        for radius in (1, 2):
            per_cell: List[List[int]] = []
            for y in range(height):
                for x in range(width):
                    per_cell.append([
                        _cell_idx(nx, ny)
                        for (nx, ny) in _cells_in_direction(
                            width, height, x, y, radius, direction)
                    ])
            neigh_by_dr[(direction, radius)] = per_cell
    tile_idx: List[List[int]] = [[] for _ in range(n_cells)]
    for rule in rules:
        if rule.kind != "tiling":
            continue
        px, py = int(rule.get("period_x")), int(rule.get("period_y"))
        for y in range(height):
            for x in range(width):
                for (ox, oy) in ((px, 0), (0, py), (px, py)):
                    nx, ny = x + ox, y + oy
                    if 0 <= nx < width and 0 <= ny < height:
                        a, b = _cell_idx(x, y), _cell_idx(nx, ny)
                        if b not in tile_idx[a]:
                            tile_idx[a].append(b)
                        if a not in tile_idx[b]:
                            tile_idx[b].append(a)

    # Per-class pairwise check set: cell indices whose adjacency
    # / tiling checks can change when this class is assigned
    # (its cells, their neighbours, their tiling partners).
    # Static -- computed once, not rebuilt per node.
    class_check_idx: List[List[int]] = []
    class_changed_idx: List[set] = []
    for i, idxs in enumerate(class_cells_idx):
        check_set = set(idxs)
        for idx in idxs:
            for per_cell in neigh_by_dr.values():
                check_set.update(per_cell[idx])
            check_set.update(tile_idx[idx])
        class_check_idx.append(sorted(check_set))
        class_changed_idx.append(set(idxs))

    # Compiled rules: plain tuples with integer indices, so the
    # hot path never calls Rule.get and never hashes a tuple.
    # Layout per kind:
    #   count: ("count", pair_idx, n, op)
    #   percentage: ("percentage", pair_idx, p, op)
    #   mixed: ("mixed", pair_idx1, n1, pair_idx2, p2)
    #   equal_division: ("equal_division", (pair_idx, ...), each)
    #   adjacency_*: (kind, first_is_color, first_val,
    #                second_is_color, second_val, direction, radius)
    #   position: ("position", cell_idx, value_id)
    #   exclusion: ("exclusion", (cell_idx, ...))
    #   construction: ("construction", (cell_idx, ...))
    #   symmetry: ("symmetry",) -- enforced by the classes
    #   tiling: ("tiling",) -- enforced by the pairwise check
    pair_index: Dict[Tuple[str, str], int] = {}
    for rule in rules:
        kind = rule.kind
        if kind in ("count", "percentage"):
            pair_index.setdefault((rule.get("target"), rule.get("value")),
                                  len(pair_index))
        elif kind == "mixed":
            pair_index.setdefault((rule.get("target"), rule.get("value1")),
                                  len(pair_index))
            pair_index.setdefault((rule.get("target"), rule.get("value2")),
                                  len(pair_index))
        elif kind == "equal_division":
            for v in rule.get("values").split(","):
                pair_index.setdefault((rule.get("target"), v),
                                      len(pair_index))
    n_pairs = len(pair_index)
    val_color_pair = [pair_index.get(("color", c), -1) for c in val_color]
    val_symbol_pair = [pair_index.get(("symbol", s), -1) for s in val_symbol]

    compiled = []
    for rule in rules:
        kind = rule.kind
        if kind == "count":
            compiled.append(("count",
                             pair_index[(rule.get("target"),
                                         rule.get("value"))],
                             int(rule.get("n")), rule.get("op")))
        elif kind == "percentage":
            compiled.append(("percentage",
                             pair_index[(rule.get("target"),
                                         rule.get("value"))],
                             int(rule.get("p")), rule.get("op")))
        elif kind == "mixed":
            compiled.append(("mixed",
                             pair_index[(rule.get("target"),
                                         rule.get("value1"))],
                             int(rule.get("n1")),
                             pair_index[(rule.get("target"),
                                         rule.get("value2"))],
                             int(rule.get("p2"))))
        elif kind == "equal_division":
            compiled.append(("equal_division",
                             tuple(pair_index[(rule.get("target"), v)]
                                   for v in rule.get("values").split(",")),
                             int(rule.get("each"))))
        elif kind in ("adjacency_ban", "adjacency_require"):
            first_kind, _, first_val = rule.get("first").partition(":")
            second_kind, _, second_val = rule.get("second").partition(":")
            compiled.append((kind, first_kind == "color", first_val,
                             second_kind == "color", second_val,
                             rule.get("direction"), int(rule.get("radius"))))
        elif kind == "position":
            want = (rule.get("color"), rule.get("symbol"))
            compiled.append(("position",
                             _cell_idx(int(rule.get("x")),
                                       int(rule.get("y"))),
                             pair_to_id[want]))
        elif kind == "exclusion":
            compiled.append(("exclusion", tuple(sorted({
                _cell_idx(x, y)
                for (x, y) in _rect_cells(
                    (int(rule.get("x0")), int(rule.get("y0")),
                     int(rule.get("x1")), int(rule.get("y1"))))
                if 0 <= x < width and 0 <= y < height
            }))))
        elif kind == "construction":
            compiled.append(("construction", tuple(sorted({
                _cell_idx(x, y)
                for (x, y) in _pyramid_cells(
                    int(rule.get("apex_x")), int(rule.get("apex_y")),
                    int(rule.get("rows")))
                if 0 <= x < width and 0 <= y < height
            }))))
        elif kind in ("symmetry", "tiling"):
            compiled.append((kind,))
        else:  # pragma: no cover - get_rule_class already refused it
            raise ValueError(f"unknown rule kind {kind!r}")

    # Incremental counters, maintained per class on assign /
    # unassign so the pruning below is O(1) per global rule
    # instead of O(cells) per node. ``obs`` counts assigned filled
    # cells per pair index that some rule cares about;
    # ``can_hold`` counts UNASSIGNED cells that could still hold
    # that pair; ``fillable`` counts unassigned cells that could
    # still be filled at all.
    class_possible_idx: List[List[int]] = []
    for ids in class_domain_ids:
        possible = set()
        for vid in ids:
            if vid < 0:
                continue
            if val_color_pair[vid] >= 0:
                possible.add(val_color_pair[vid])
            if val_symbol_pair[vid] >= 0:
                possible.add(val_symbol_pair[vid])
        class_possible_idx.append(sorted(possible))
    obs = [0] * n_pairs
    can_hold = [0] * n_pairs
    for i, idxs in enumerate(class_cells_idx):
        for pidx in class_possible_idx[i]:
            can_hold[pidx] += len(idxs)
    fillable = [0]
    for i, idxs in enumerate(class_cells_idx):
        if class_possible_idx[i]:
            fillable[0] += len(idxs)
    filled_now = [0]

    _MISSING = -2  # unassigned cell (distinct from -1 = empty)
    assignment: List[int] = [_MISSING] * n_cells
    solutions: List[Drawing] = []
    nodes = [0]
    budget_hit = [False]

    def _assign_class(ci: int, val: int) -> None:
        members = class_cells_idx[ci]
        size = len(members)
        for idx in members:
            assignment[idx] = val
        for pidx in class_possible_idx[ci]:
            can_hold[pidx] -= size
        if class_possible_idx[ci]:
            fillable[0] -= size
        if val >= 0:
            filled_now[0] += size
            pc = val_color_pair[val]
            if pc >= 0:
                obs[pc] += size
            ps = val_symbol_pair[val]
            if ps >= 0:
                obs[ps] += size

    def _unassign_class(ci: int, val: int) -> None:
        members = class_cells_idx[ci]
        size = len(members)
        for idx in members:
            assignment[idx] = _MISSING
        for pidx in class_possible_idx[ci]:
            can_hold[pidx] += size
        if class_possible_idx[ci]:
            fillable[0] += size
        if val >= 0:
            filled_now[0] -= size
            pc = val_color_pair[val]
            if pc >= 0:
                obs[pc] -= size
            ps = val_symbol_pair[val]
            if ps >= 0:
                obs[ps] -= size

    def _partial_ok(ci: int) -> bool:
        """Monotone-safe pruning on the current partial assignment.
        Returns False only when no completion can satisfy every
        rule. Percentage / mixed bounds are loose over-approximations
        (they never prune a completable assignment).

        Only the cells in this class's check set are re-checked
        for the pairwise rules: any violation not involving the
        just-assigned class would already have been caught when
        its own cells were assigned. The global rules (count /
        division / percentage / mixed) read the incremental
        counters, so they are O(1).
        """
        filled = filled_now[0]
        to_check = class_check_idx[ci]
        changed_set = class_changed_idx[ci]

        for entry in compiled:
            kind = entry[0]
            if kind == "position":
                _, cell_idx, value_id = entry
                if cell_idx in changed_set:
                    if assignment[cell_idx] != value_id:
                        return False
            elif kind == "exclusion":
                for idx in entry[1]:
                    if idx in changed_set and assignment[idx] >= 0:
                        return False
            elif kind == "count":
                _, pidx, n, op = entry
                observed = obs[pidx]
                if op == "==":
                    if observed > n or observed + can_hold[pidx] < n:
                        return False
                elif op == "<=":
                    if observed > n:
                        return False
                elif op == ">=":
                    if observed + can_hold[pidx] < n:
                        return False
            elif kind == "equal_division":
                _, pidxs, each = entry
                total = len(pidxs) * each
                if filled > total:
                    return False
                if filled + fillable[0] < total:
                    return False
                for pidx in pidxs:
                    observed = obs[pidx]
                    if observed > each \
                            or observed + can_hold[pidx] < each:
                        return False
            elif kind == "percentage":
                _, pidx, p, op = entry
                observed = obs[pidx]
                max_v = can_hold[pidx]
                max_fill = fillable[0]
                # O(1) bound: required(T) = half_up(p*T/100) is
                # non-decreasing in T and rises by at most 1 per
                # step, so over T in [lo, hi] it takes every
                # integer in [required(lo), required(hi)]. A
                # completion exists iff that interval meets the
                # feasible interval (see the ==/>=/<= cases).
                # (required(T) <= T always, since p <= 100, so
                # the "hi = min(observed+max_v, total)" cap is
                # just observed+max_v.) Loose over-approximation:
                # it never prunes a completable assignment.
                lo_total = filled
                hi_total = filled + max_fill
                if p > 0:
                    # An empty drawing fails a positive
                    # percentage (see _check_percentage), so
                    # total 0 is never a valid completion.
                    lo_total = max(lo_total, 1)
                if lo_total > hi_total:
                    return False
                if p == 0:
                    if op == "==":
                        possible = (observed == 0)
                    elif op == ">=":
                        possible = True
                    else:  # "<="
                        possible = (observed == 0)
                elif op == "==":
                    possible = (
                        percent_to_count(p, lo_total) <= observed + max_v
                        and percent_to_count(p, hi_total) >= observed)
                elif op == ">=":
                    possible = (
                        percent_to_count(p, lo_total) <= observed + max_v)
                else:  # "<="
                    possible = (observed <= percent_to_count(p, hi_total))
                if not possible:
                    return False
            elif kind == "mixed":
                _, pidx1, n1, pidx2, p2 = entry
                observed1 = obs[pidx1]
                if observed1 > n1 \
                        or observed1 + can_hold[pidx1] < n1:
                    return False
                # Loose bound on the percentage-of-rest part, O(1)
                # by the same monotonicity argument as percentage:
                # rest = total - n1 ranges over
                # [max(0, filled-n1), filled+max_fill-n1], and
                # required2(rest) takes every integer in between.
                observed2 = obs[pidx2]
                max_v2 = can_hold[pidx2]
                max_fill = fillable[0]
                lo_rest = max(0, filled - n1)
                hi_rest = filled + max_fill - n1
                if hi_rest < lo_rest:
                    return False
                if p2 == 0:
                    possible = (observed2 == 0)
                else:
                    possible = (
                        percent_to_count(p2, lo_rest) <= observed2 + max_v2
                        and percent_to_count(p2, hi_rest) >= observed2)
                if not possible:
                    return False
            elif kind in ("adjacency_ban", "adjacency_require"):
                _, first_is_color, first_val, second_is_color, \
                    second_val, direction, radius = entry
                neigh_lists = neigh_by_dr[(direction, radius)]
                for pos in to_check:
                    val = assignment[pos]
                    if val < 0:
                        continue
                    if (val_color[val] if first_is_color
                            else val_symbol[val]) != first_val:
                        continue
                    neigh = neigh_lists[pos]
                    if kind == "adjacency_ban":
                        for nb in neigh:
                            other = assignment[nb]
                            if other < 0:
                                continue
                            if (val_color[other] if second_is_color
                                    else val_symbol[other]) == second_val:
                                return False
                    else:
                        all_decided = True
                        found = False
                        for nb in neigh:
                            other = assignment[nb]
                            if other == _MISSING:
                                all_decided = False
                                break
                            if other >= 0 and (
                                    val_color[other] if second_is_color
                                    else val_symbol[other]) == second_val:
                                found = True
                        if all_decided and not found:
                            return False
            elif kind == "tiling":
                for pos in to_check:
                    val = assignment[pos]
                    if val < 0:
                        continue
                    for partner in tile_idx[pos]:
                        other = assignment[partner]
                        if other < 0:
                            continue
                        if other != val:
                            return False
            elif kind == "construction":
                for idx in entry[1]:
                    if idx in changed_set and assignment[idx] == -1:
                        return False
        return True

    def _build() -> Drawing:
        filled_blocks = [
            Block(x=idx % width, y=idx // width,
                  color=val_color[val], symbol=val_symbol[val])
            for idx, val in enumerate(assignment) if val >= 0
        ]
        return Drawing.from_cells(width, height, filled_blocks)

    def _search(i: int) -> None:
        nodes[0] += 1
        # Node budget ONLY bounds the search (Round 6
        # determinism: a wall-clock cut here made the count --
        # and therefore every downstream verdict -- depend on
        # machine load, so the same seed issued different rule
        # sets; see the module docstring).
        if nodes[0] > node_budget:
            budget_hit[0] = True
            return
        if len(solutions) >= cap:
            return
        if i == n_vars:
            drawing = _build()
            if all(check_rule(rule, drawing).satisfied for rule in rules):
                solutions.append(drawing)
            return
        ci = order[i]
        for val in class_domain_ids[ci]:
            if budget_hit[0] or len(solutions) >= cap:
                return
            _assign_class(ci, val)
            if _partial_ok(ci):
                _search(i + 1)
            _unassign_class(ci, val)

    _search(0)
    return CountOutcome(
        count=len(solutions),
        solutions=solutions,
        nodes=nodes[0],
        seconds=time.monotonic() - t0,
        # Exact only when the search ran to completion: hitting the
        # cap means the count is a LOWER BOUND ("at least cap"),
        # not the true total. (Earlier code reported exhausted=True
        # on a cap hit, so capped counts were treated as exact and
        # every scoring candidate tied at the cap -- the loop could
        # not tell which candidate cut the most. Measured live on
        # a 5x5 task: all candidates scored 32 at cap 32 while the
        # true counts were in the thousands.)
        exhausted=not budget_hit[0] and len(solutions) < cap,
    )



# ---------------------------------------------------------------------------
# Freedom analysis (unmentioned-attribute collapse)
# ---------------------------------------------------------------------------


def _freedom_orbit(cell: Tuple[int, int], ideal: Drawing,
                    rules: Sequence[Rule]) -> List[Tuple[int, int]]:
    """Cells that must change together with ``cell`` when one of
    its attributes is swapped: the closure under mirror orbits
    (symmetry rules) and filled shifted partners (tiling rules).
    Every cell in the closure holds the same block as ``cell`` in
    the ideal -- symmetry and tiling both force equal blocks, and
    the ideal satisfies its rules -- so swapping one attribute on
    the whole orbit preserves every equality the two rules impose.
    Swapping a single cell instead breaks symmetry/tiling
    (found live: a 3x11 task with symmetry=both + tiling raised
    the freedom-witness assertion). Only filled tiling partners
    join the orbit: an empty partner imposes no equality.
    """
    width, height = ideal.width, ideal.height
    filled = {(b.x, b.y) for b in ideal.filled_cells()}
    orbit = {cell}
    stack = [cell]
    while stack:
        (x, y) = stack.pop()
        linked = []
        for rule in rules:
            if rule.kind == "symmetry":
                axis = rule.get("axis")
                axes = ("vertical", "horizontal") if axis == "both" else (axis,)
                for ax in axes:
                    linked.append((width - 1 - x, y) if ax == "vertical"
                                  else (x, height - 1 - y))
            elif rule.kind == "tiling":
                px, py = int(rule.get("period_x")), int(rule.get("period_y"))
                for (ox, oy) in ((px, 0), (0, py), (px, py),
                                 (-px, 0), (0, -py), (-px, -py)):
                    nx, ny = x + ox, y + oy
                    if (0 <= nx < width and 0 <= ny < height
                            and (nx, ny) in filled):
                        linked.append((nx, ny))
        for nxt in linked:
            if nxt not in orbit:
                orbit.add(nxt)
                stack.append(nxt)
    return sorted(orbit)


def _freedom_witness(ideal: Drawing, rules: Sequence[Rule],
                     alphabet: Sequence[str],
                     colors: Sequence[str]) -> Optional[Drawing]:
    """A second real solution built from the ideal by swapping one
    unmentioned attribute on a whole freedom orbit (see
    ``_freedom_orbit``), or None when the ideal holds no
    unmentioned attribute with an alternative. See the module
    docstring: two real drawings differing only in unmentioned
    attributes collapse to one domain drawing, so this check is
    what makes the counter sound for the real-drawings question.
    The witness is verified against every rule before it is
    returned; a failure here is an internal error, not a verdict.
    """
    mentioned_colors, mentioned_symbols, _, _ = _mentioned_values(
        rules, alphabet, colors)
    unmentioned_colors = [c for c in colors if c not in mentioned_colors]
    unmentioned_symbols = [s for s in alphabet if s not in mentioned_symbols]
    spec = {(b.x, b.y): (b.color, b.symbol) for b in ideal.filled_cells()}
    for block in ideal.filled_cells():
        if block.color in unmentioned_colors and len(unmentioned_colors) >= 2:
            alt = next(c for c in unmentioned_colors if c != block.color)
            changed = spec.copy()
            for (x, y) in _freedom_orbit((block.x, block.y), ideal, rules):
                changed[(x, y)] = (alt, changed[(x, y)][1])
            witness = Drawing.from_cells(
                ideal.width, ideal.height,
                [Block(x=x, y=y, color=c, symbol=s)
                 for (x, y), (c, s) in sorted(changed.items())])
            if all(check_rule(r, witness).satisfied for r in rules):
                return witness
            raise AssertionError(
                "freedom witness violates a rule: the reduced-domain "
                "argument is broken for this rule set")
        if block.symbol in unmentioned_symbols and len(unmentioned_symbols) >= 2:
            alt = next(s for s in unmentioned_symbols if s != block.symbol)
            changed = spec.copy()
            for (x, y) in _freedom_orbit((block.x, block.y), ideal, rules):
                changed[(x, y)] = (changed[(x, y)][0], alt)
            witness = Drawing.from_cells(
                ideal.width, ideal.height,
                [Block(x=x, y=y, color=c, symbol=s)
                 for (x, y), (c, s) in sorted(changed.items())])
            if all(check_rule(r, witness).satisfied for r in rules):
                return witness
            raise AssertionError(
                "freedom witness violates a rule: the reduced-domain "
                "argument is broken for this rule set")
    return None


def _mapped_ideal(ideal: Drawing, rules: Sequence[Rule],
                  alphabet: Sequence[str],
                  colors: Sequence[str]) -> Drawing:
    """The ideal mapped into the reduced domain: unmentioned
    attributes replaced by their representatives. Used to tell
    which counted solution is the ideal's image."""
    _, _, other_c, other_s = _mentioned_values(rules, alphabet, colors)
    mentioned_colors, mentioned_symbols, _, _ = _mentioned_values(
        rules, alphabet, colors)
    blocks = []
    for b in ideal.filled_cells():
        color = b.color if b.color in mentioned_colors else other_c
        symbol = b.symbol if b.symbol in mentioned_symbols else other_s
        blocks.append(Block(x=b.x, y=b.y, color=color, symbol=symbol))
    return Drawing.from_cells(ideal.width, ideal.height, blocks)


def _enumeration_feasible(rules: Sequence[Rule], width: int,
                          height: int) -> bool:
    """Whether the exhaustive counter can still decide this grid
    + rule set. Mirrors the size boundary in
    ``engine/drawing.py`` (``_uniqueness_attemptable``): small
    grids always; medium grids with few symmetry classes
    (structural pinning) or a tiling rule. Where this is True,
    enumeration stays the small-grid cross-check and its
    verdict is the one :func:`check_uniqueness` reports; where
    it is False, a propagation proof is the verdict."""
    n_cells = width * height
    if n_cells <= 25:
        return True
    if len(_symmetry_classes(rules, width, height)) <= 12:
        return True
    if n_cells <= 49 and any(r.kind == "tiling" for r in rules):
        return True
    return False


def check_uniqueness(rules: Sequence[Any], ideal: Drawing,
                     width: int, height: int,
                     alphabet: Sequence[str], colors: Sequence[str],
                     cap: int = 2,
                     node_budget: int = DEFAULT_NODE_BUDGET,
                     time_budget_s: float = DEFAULT_TIME_BUDGET_S) -> UniquenessReport:
    """Decide whether the rule set admits exactly one drawing.

    Propagation is tried FIRST (``engine.propagate``, plain
    fixpoint as a fast pre-pass -- no probing here): a "proven"
    propagation result is a proof of exactly one satisfying
    drawing in polynomial time, with no enumeration. Where the
    exhaustive counter can still decide (small grids -- see
    :func:`_enumeration_feasible`), enumeration stays the
    small-grid cross-check and its verdict is the one reported,
    so a propagation proof on a small grid is reported as
    "exhaustive" exactly as before; where enumeration cannot
    decide (large grids), the propagation verdict is reported
    (method "propagation"). On "stalled" or "contradiction"
    the exhaustive counter below runs unchanged as the fallback
    (a contradiction on a valid task would be a propagator bug
    -- it is not hidden: the fallback decides, and the
    propagation tests assert it never happens on a valid
    generated task).

    Returns a report; ``unique`` is True only on a proven
    exhaustive count of exactly one solution, or on a proven
    propagation result, with no freedom witness. Raises
    ValueError when the ideal itself violates a rule (a
    generator bug, not a verdict). ``time_budget_s`` is
    accepted for call compatibility but never cuts the count
    (Round 6 determinism -- only the node budget binds)."""
    from .propagate import prove_unique
    from .rules import _coerce_rule

    rules = [_coerce_rule(r) for r in rules]
    bad = [r for r in check_rules(rules, ideal) if not r.satisfied]
    if bad:
        raise ValueError(
            "ideal drawing violates its own rules: " + "; ".join(
                f"{r.rule_id}: {r.evidence}" for r in bad))
    frac = position_rule_fraction(rules)
    t_prop = time.monotonic()
    prop_result = prove_unique(
        rules, ideal, width, height, colors, alphabet, probe=False)
    prop_seconds = time.monotonic() - t_prop
    if prop_result.status == "proven" and not _enumeration_feasible(
            rules, width, height):
        return UniquenessReport(
            unique=True, method="propagation",
            detail=(f"exactly one satisfying drawing, proven by "
                    f"deterministic forced propagation in "
                    f"{prop_result.n_steps} steps, "
                    f"{prop_seconds:.2f}s"),
            second_solution=None, nodes=prop_result.n_steps,
            seconds=prop_seconds, position_rule_fraction=frac)
    outcome = count_solutions(rules, width, height, alphabet, colors,
                              cap=cap, node_budget=node_budget,
                              time_budget_s=time_budget_s, ideal=ideal)
    frac = position_rule_fraction(rules)
    # Two or more distinct satisfying drawings prove non-unique
    # whether or not the search exhausted: the count is a lower
    # bound, and 2 is already enough. (Checked before the
    # exhaustion test, because a capped count of 2 is not
    # "unproven" -- it is a disproof of uniqueness.)
    if outcome.count >= 2:
        mapped = _mapped_ideal(ideal, rules, alphabet, colors)
        second = next((s for s in outcome.solutions if s != mapped),
                      outcome.solutions[0])
        return UniquenessReport(
            unique=False, method="not-unique",
            detail=(f"{outcome.count}+ satisfying drawings found "
                    f"(capped at {cap}) in {outcome.nodes} nodes, "
                    f"{outcome.seconds:.2f}s; a second solution differs "
                    f"from the ideal"),
            second_solution=second, nodes=outcome.nodes,
            seconds=outcome.seconds, position_rule_fraction=frac)
    if not outcome.exhausted:
        return UniquenessReport(
            unique=False, method="unproven",
            detail=(f"exhaustive check unproven: budget hit after "
                    f"{outcome.nodes} nodes in {outcome.seconds:.2f}s "
                    f"(cap {cap} solutions, found {outcome.count})"),
            second_solution=None, nodes=outcome.nodes,
            seconds=outcome.seconds, position_rule_fraction=frac)
    if outcome.count == 0:
        raise AssertionError(
            "uniqueness counter found 0 solutions although the ideal "
            "satisfies every rule: the counter is broken for this "
            "rule set")
    # Exactly one domain solution: check the freedom collapse.
    witness = _freedom_witness(ideal, rules, alphabet, colors)
    if witness is not None:
        return UniquenessReport(
            unique=False, method="not-unique",
            detail=("exactly one domain solution, but a second real "
                    "drawing exists: an unmentioned attribute of the "
                    "ideal can be swapped without breaking any rule"),
            second_solution=witness, nodes=outcome.nodes,
            seconds=outcome.seconds, position_rule_fraction=frac)
    return UniquenessReport(
        unique=True, method="exhaustive",
        detail=(f"exactly one satisfying drawing, proven by exhaustive "
                f"enumeration in {outcome.nodes} nodes, "
                f"{outcome.seconds:.2f}s"),
        second_solution=None, nodes=outcome.nodes,
        seconds=outcome.seconds, position_rule_fraction=frac)


def check_uniqueness_expanded(
        rules: Sequence[Any], ideal: Drawing,
        width: int, height: int,
        alphabet: Sequence[str], colors: Sequence[str],
        cap: int = 2,
        node_budget: int = DEFAULT_NODE_BUDGET,
        time_budget_s: float = DEFAULT_TIME_BUDGET_S) -> UniquenessReport:
    """``check_uniqueness`` over the expanded domain (palette +
    mentioned symbols + one fresh representative): the verdict
    that matches an unconstrained prompt/scorer, where any
    symbol may be used. See the module docstring for the
    reduction from the infinite symbol domain to this finite
    one."""
    from .rules import _coerce_rule
    coerced = [_coerce_rule(r) for r in rules]
    return check_uniqueness(
        coerced, ideal, width, height,
        expanded_alphabet(alphabet, coerced), colors,
        cap=cap, node_budget=node_budget, time_budget_s=time_budget_s)


# ---------------------------------------------------------------------------
# Pinning ratio
# ---------------------------------------------------------------------------


def position_rule_fraction(rules: Sequence[Any]) -> float:
    """Share of the rule set that is per-cell ``position`` rules.
    Uniqueness must come from interacting global rules, so this
    must stay a minority (< 0.5)."""
    rules = list(rules)
    if not rules:
        return 0.0
    n_position = sum(1 for r in rules
                     if (r.kind if hasattr(r, "kind") else r.get("kind")) == "position")
    return n_position / len(rules)


def position_add_allowed(rules: Sequence[Any]) -> bool:
    """True iff adding ONE more ``position`` rule to ``rules``
    keeps position rules a minority (< 0.5) of the rule set.
    The loop and the floor repair must never breach this: a
    unique task whose rules are half (or more) position rules
    is transcription, not interaction of global constraints.
    Measured: a 4x4 task came out of the loop at exactly 0.5
    before this guard existed; the guard makes that impossible.
    """
    rules = list(rules)
    n_position = sum(1 for r in rules
                     if (r.kind if hasattr(r, "kind") else r.get("kind")) == "position")
    return 2 * (n_position + 1) < len(rules) + 1


# ---------------------------------------------------------------------------
# Confirmed tasks (benchmark policy, manager's decision under
# Mohamed's full autonomy, 2026-12-10)
# ---------------------------------------------------------------------------

#: Uniqueness methods that count as a PROOF for the confirmed
#: policy: exhaustive enumeration, or the construction proof
#: (deterministic forced propagation). "unproven" and
#: "not-unique" / "not-checked" never confirm a task.
CONFIRMED_UNIQUENESS_METHODS: Tuple[str, ...] = (
    "exhaustive", "propagation",
)

#: Fresh-symbol representatives for the expanded (unconstrained)
#: uniqueness domain, in preference order. The first candidate
#: that is neither in the palette nor mentioned by any rule is
#: the representative; it is never issued in a prompt or an
#: ideal, it only stands for "some symbol outside the palette".
NOVEL_SYMBOL_CANDIDATES: Tuple[str, ...] = (
    "\u00a7", "\u00b6", "\u2020", "\u2021",
    "\u03a9", "\u03bb", "\u03c0", "\u221e",
)


def rule_mentions_symbol(rule: Rule, symbol: str) -> bool:
    """Whether ``rule`` mentions ``symbol`` as a symbol value
    (count / percentage / mixed / equal-division values,
    adjacency sides, position symbol). Colour values with the
    same spelling do not count."""
    kind = rule.kind
    if kind in ("count", "percentage"):
        return rule.get("target") == "symbol" and rule.get("value") == symbol
    if kind == "mixed":
        return rule.get("target") == "symbol" and symbol in (
            rule.get("value1"), rule.get("value2"))
    if kind == "equal_division":
        return rule.get("target") == "symbol" and symbol in \
            rule.get("values").split(",")
    if kind in ("adjacency_ban", "adjacency_require"):
        for side in (rule.get("first"), rule.get("second")):
            skind, _, value = side.partition(":")
            if skind == "symbol" and value == symbol:
                return True
        return False
    if kind == "position":
        return rule.get("symbol") == symbol
    return False


def fresh_novel_symbol(alphabet: Sequence[str],
                       rules: Sequence[Rule]) -> str:
    """The fresh representative symbol for ``alphabet`` +
    ``rules``: first candidate outside the palette and
    mentioned by no rule."""
    for cand in NOVEL_SYMBOL_CANDIDATES:
        if cand not in alphabet and not any(
                rule_mentions_symbol(r, cand) for r in rules):
            return cand
    raise ValueError(
        "every novel-symbol candidate is in the palette or mentioned")


def expanded_alphabet(alphabet: Sequence[str],
                      rules: Sequence[Rule]) -> List[str]:
    """The expanded uniqueness alphabet: palette, plus every
    symbol the rules mention (so an imported rule about an
    off-palette symbol is decided, not assumed away), plus one
    fresh representative for every other writable symbol. See
    the module docstring for why one representative decides
    the infinite domain."""
    out = list(alphabet)
    for rule in rules:
        mentioned: List[str] = []
        if rule.kind in ("count", "percentage") and \
                rule.get("target") == "symbol":
            mentioned = [rule.get("value")]
        elif rule.kind == "mixed" and rule.get("target") == "symbol":
            mentioned = [rule.get("value1"), rule.get("value2")]
        elif rule.kind == "equal_division" and \
                rule.get("target") == "symbol":
            mentioned = rule.get("values").split(",")
        elif rule.kind in ("adjacency_ban", "adjacency_require"):
            for side in (rule.get("first"), rule.get("second")):
                skind, _, value = side.partition(":")
                if skind == "symbol":
                    mentioned.append(value)
        elif rule.kind == "position":
            mentioned = [rule.get("symbol")]
        for value in mentioned:
            if value not in out:
                out.append(value)
    out.append(fresh_novel_symbol(alphabet, rules))
    return out


def _task_field(task: Any, name: str, default: Any = None) -> Any:
    if isinstance(task, dict):
        return task.get(name, default)
    return getattr(task, name, default)


def is_confirmed(task: Any) -> bool:
    """True iff ``task`` is CONFIRMED: its ideal is proven
    correct AND its uniqueness is proven.

    The ideal-correctness half is discharged at generation time
    by the feasibility gate (``engine.rules.validate_rule_set``
    with the constructed drawing as witness) + verification with
    the same checker that scores models + the
    never-asks-without-ideal gate (``engine.verify.
    validate_task_complete``). A task that passed those gates
    and was issued carries a proven-correct ideal; this helper
    does NOT silently equate "issued" with "confirmed" -- it
    states the discharge explicitly here, and it requires the
    uniqueness half on the task record itself: ``unique`` is
    True AND ``uniqueness_method`` is one of
    ``CONFIRMED_UNIQUENESS_METHODS`` (``"exhaustive"`` or
    ``"propagation"``). An unproven task (unique False, or a
    method of "unproven" / "not-unique" / "not-checked") is
    never confirmed: it is a secondary diagnostic only, never
    part of headline benchmark numbers.
    """
    return bool(_task_field(task, "unique", False)) and str(
        _task_field(task, "uniqueness_method", "")) in \
        CONFIRMED_UNIQUENESS_METHODS


def filter_confirmed(tasks: Sequence[Any]) -> List[Any]:
    """The confirmed tasks among ``tasks``, in order. Only
    confirmed tasks go into headline benchmark numbers;
    unproven tasks are labelled secondary diagnostics only."""
    return [task for task in tasks if is_confirmed(task)]


# ---------------------------------------------------------------------------
# Discriminating rules
# ---------------------------------------------------------------------------


def _rule_holds(rule: Rule, drawing: Drawing) -> bool:
    return check_rule(rule, drawing).satisfied


def _discriminator_candidates(ideal: Drawing, other: Drawing,
                              existing_rules: Sequence[Rule],
                              width: int, height: int,
                              alphabet: Sequence[str],
                              colors: Sequence[str],
                              shape_kind: str = "") -> List[Tuple[int, str, Rule]]:
    """The ranked candidate list shared by :func:`find_discriminator`
    and :func:`find_discriminators`: (rank, canonical text, rule),
    sorted best-first. See :func:`find_discriminator` for the
    ranking and the rules."""
    existing = {rule_identity(r) for r in existing_rules}
    candidates: List[Tuple[int, str, Rule]] = []

    def _offer(rank: int, rule: Rule) -> None:
        from .rules import rule_identity
        if rule_identity(rule) in existing:
            return
        if not _rule_holds(rule, ideal):
            return
        if _rule_holds(rule, other):
            return
        candidates.append((rank, rule_identity(rule), rule))

    def _is_symmetric(drawing: Drawing, axis: str) -> bool:
        if axis == "both":
            return (drawing.is_symmetric("vertical")
                    and drawing.is_symmetric("horizontal"))
        return drawing.is_symmetric(axis)

    # Rank 0 -- structural.
    for axis in ("vertical", "horizontal", "both"):
        if _is_symmetric(ideal, axis) and not _is_symmetric(other, axis):
            _offer(0, Rule("symmetry", rule_params("symmetry", axis=axis)))
    for px in (1, 2, 3):
        for py in (1, 2, 3):
            if px >= width and py >= height:
                continue
            rule = Rule("tiling", rule_params(
                "tiling", period_x=str(px), period_y=str(py)))
            _offer(0, rule)
    if shape_kind == "pyramid":
        top = min((b.y for b in ideal.filled_cells()), default=None)
        if top is not None:
            top_cells = [b for b in ideal.filled_cells() if b.y == top]
            if len(top_cells) == 1:
                apex = top_cells[0]
                rows = 0
                ok = True
                while ok:
                    y = apex.y + rows
                    want = {(apex.x - rows + k, y)
                            for k in range(2 * rows + 1)}
                    have = {(b.x, b.y) for b in ideal.filled_cells()
                            if b.y == y}
                    if want <= have:
                        rows += 1
                    else:
                        ok = False
                if rows >= 1:
                    _offer(0, Rule("construction", rule_params(
                        "construction", shape="pyramid",
                        apex_x=str(apex.x), apex_y=str(apex.y),
                        rows=str(rows))))

    # Rank 1 -- whole-multiset (equal division).
    for target in ("color", "symbol"):
        used = (ideal.colors_used() if target == "color"
                else ideal.symbols_used())
        pick = (ideal.count_by_color if target == "color"
                else ideal.count_by_symbol)
        for n_values in (2, 3):
            if len(used) < n_values:
                continue
            for values in _combinations_sorted(used, n_values):
                counts = [pick(v) for v in values]
                if len(set(counts)) != 1 or counts[0] < 1:
                    continue
                each = counts[0]
                if each * n_values > ideal.n_filled:
                    continue
                _offer(1, Rule("equal_division", rule_params(
                    "equal_division", target=target,
                    values=",".join(values), each=str(each))))

    # Rank 2 -- counts / percentages / mixed.
    for target in ("color", "symbol"):
        used = (ideal.colors_used() if target == "color"
                else ideal.symbols_used())
        pick = (ideal.count_by_color if target == "color"
                else ideal.count_by_symbol)
        pool = sorted(set(list(used) + list(
            colors if target == "color" else alphabet)))
        for value in pool:
            n = pick(value)
            _offer(2, Rule("count", rule_params(
                "count", target=target, value=value, n=str(n), op="==")))
            total = ideal.n_filled
            if total > 0:
                for p in range(1, 100):
                    if percent_to_count(p, total) == n:
                        _offer(2, Rule("percentage", rule_params(
                            "percentage", target=target, value=value,
                            p=str(p), op="==")))
                        break
        for value1 in used:
            for value2 in used:
                if value1 == value2:
                    continue
                n1 = pick(value1)
                rest = ideal.n_filled - n1
                if rest <= 0:
                    continue
                n2 = pick(value2)
                for p2 in range(1, 100):
                    if percent_to_count(p2, rest) == n2:
                        _offer(2, Rule("mixed", rule_params(
                            "mixed", target=target, value1=value1,
                            n1=str(n1), value2=value2, p2=str(p2))))
                        break

    # Rank 3 -- adjacency.
    sides = sorted(
        {f"color:{c}" for c in ideal.colors_used()}
        | {f"symbol:{s}" for s in ideal.symbols_used()}
        | {f"color:{c}" for c in other.colors_used()}
        | {f"symbol:{s}" for s in other.symbols_used()})
    for first in sides:
        # Vacuous on the ideal: the first side never appears.
        if not any(_side_matches(first, b) for b in ideal.filled_cells()):
            continue
        for second in sides:
            for direction in ("any", "left", "right"):
                for radius in (1, 2):
                    for kind in ("adjacency_ban", "adjacency_require"):
                        _offer(3, Rule(kind, rule_params(
                            kind, first=first, second=second,
                            direction=direction, radius=str(radius))))

    # Rank 4 -- exclusion of a cell the other fills but the ideal leaves empty.
    ideal_filled = {(b.x, b.y) for b in ideal.filled_cells()}
    for block in other.filled_cells():
        pos = (block.x, block.y)
        if pos not in ideal_filled:
            _offer(4, Rule("exclusion", rule_params(
                "exclusion", x0=str(pos[0]), y0=str(pos[1]),
                x1=str(pos[0]), y1=str(pos[1]))))

    # Rank 5 -- position: LAST resort only.
    for block in ideal.filled_cells():
        other_block = other.at(block.x, block.y)
        if other_block is None or (other_block.color, other_block.symbol) != (block.color, block.symbol):
            _offer(5, Rule("position", rule_params(
                "position", x=str(block.x), y=str(block.y),
                color=block.color, symbol=block.symbol)))

    if not candidates:
        return []
    candidates.sort(key=lambda item: (item[0], item[1]))
    return candidates


def find_discriminator(ideal: Drawing, other: Drawing,
                       existing_rules: Sequence[Rule],
                       width: int, height: int,
                       alphabet: Sequence[str],
                       colors: Sequence[str],
                       shape_kind: str = "") -> Optional[Rule]:
    """One rule that holds on ``ideal`` and fails on ``other``.

    Candidates are ranked: structural (symmetry / tiling /
    construction) first, then whole-multiset (equal division),
    then counts / percentages / mixed, then adjacency, then
    exclusion, and per-cell ``position`` LAST -- a position rule
    is only ever added when no global rule discriminates the
    pair. A candidate that is already in the rule set, or that is
    vacuous on the ideal (an adjacency rule whose first side never
    appears in the ideal), is skipped. Returns None when no
    candidate discriminates the pair. Deterministic.
    """
    ranked = _discriminator_candidates(
        ideal, other, existing_rules, width, height, alphabet, colors,
        shape_kind=shape_kind)
    return ranked[0][2] if ranked else None


def find_discriminators(ideal: Drawing, other: Drawing,
                        existing_rules: Sequence[Rule],
                        width: int, height: int,
                        alphabet: Sequence[str],
                        colors: Sequence[str],
                        shape_kind: str = "") -> List[Rule]:
    """All discriminating rules, ranked best-first (same ranking
    as :func:`find_discriminator`, which returns the first of
    this list). The uniqueness loop scores this shortlist by
    counting with each candidate added, instead of guessing
    which discriminator cuts the solution set most."""
    return [rule for (_, _, rule) in _discriminator_candidates(
        ideal, other, existing_rules, width, height, alphabet, colors,
        shape_kind=shape_kind)]


def _combinations_sorted(values: Sequence[str], n: int):
    import itertools
    return [tuple(c) for c in itertools.combinations(sorted(values), n)]


def _side_matches(side: str, block: Block) -> bool:
    kind, _, value = side.partition(":")
    return (block.color if kind == "color" else block.symbol) == value


# ---------------------------------------------------------------------------
# The GENERATE -> CHECK -> ADD RULE loop
# ---------------------------------------------------------------------------


def enforce_uniqueness(rules: Sequence[Rule], ideal: Drawing,
                       width: int, height: int,
                       alphabet: Sequence[str], colors: Sequence[str],
                       shape_kind: str = "",
                       max_additions: int = MAX_DISCRIMINATORS,
                       node_budget: int = DEFAULT_NODE_BUDGET,
                       time_budget_s: float = DEFAULT_TIME_BUDGET_S,
                       loop_time_budget_s: float = 30.0) -> Tuple[List[Rule], UniquenessReport]:
    """The GENERATE -> CHECK -> ADD RULE loop over the palette
    domain (constrained mode). See
    :func:`_enforce_uniqueness_impl` for the loop itself and
    :func:`enforce_uniqueness_expanded` for the unconstrained
    any-symbol domain."""
    return _enforce_uniqueness_impl(
        rules, ideal, width, height, alphabet, alphabet, None,
        colors, shape_kind=shape_kind, max_additions=max_additions,
        node_budget=node_budget, time_budget_s=time_budget_s,
        loop_time_budget_s=loop_time_budget_s)


def enforce_uniqueness_expanded(
        rules: Sequence[Rule], ideal: Drawing,
        width: int, height: int,
        alphabet: Sequence[str], colors: Sequence[str],
        shape_kind: str = "",
        max_additions: int = MAX_DISCRIMINATORS,
        node_budget: int = DEFAULT_NODE_BUDGET,
        time_budget_s: float = DEFAULT_TIME_BUDGET_S,
        loop_time_budget_s: float = 30.0) -> Tuple[List[Rule], UniquenessReport]:
    """``enforce_uniqueness`` over the expanded domain: the
    loop counts solutions over palette + mentioned symbols +
    one fresh representative, so a ``unique`` verdict covers
    every writable symbol, matching the unconstrained prompt
    ("any symbol may be used") and scorer. Discriminators are
    drawn from the palette alphabet and any candidate
    mentioning the representative is forbidden (it must stay
    fresh). The representative never appears in the issued
    rules, prompt, or ideal."""
    representative = fresh_novel_symbol(alphabet, rules)
    final_rules, report = _enforce_uniqueness_impl(
        rules, ideal, width, height, alphabet,
        expanded_alphabet(alphabet, rules), representative,
        colors, shape_kind=shape_kind, max_additions=max_additions,
        node_budget=node_budget, time_budget_s=time_budget_s,
        loop_time_budget_s=loop_time_budget_s)
    if report.unique:
        report.detail += (
            f"; uniqueness domain expanded with one fresh "
            f"unmentioned symbol representative ({representative}), "
            f"so the claim covers every writable symbol, not only "
            f"the palette")
    return final_rules, report


def _enforce_uniqueness_impl(
        rules: Sequence[Rule], ideal: Drawing,
        width: int, height: int,
        alphabet: Sequence[str],
        check_alphabet: Sequence[str],
        forbidden_discriminator_symbol: Optional[str],
        colors: Sequence[str],
        shape_kind: str = "",
        max_additions: int = MAX_DISCRIMINATORS,
        node_budget: int = DEFAULT_NODE_BUDGET,
        time_budget_s: float = DEFAULT_TIME_BUDGET_S,
        loop_time_budget_s: float = 30.0) -> Tuple[List[Rule], UniquenessReport]:
    """Run the loop: check uniqueness, and while a second solution
    exists, add one discriminating rule and check again.

    The discriminator added each round is CHOSEN BY MEASUREMENT:
    the shortlist (best 2 per rank for ranks 0-2, best 1 per rank
    for ranks 3-5) is scored by a density probe: counting with
    each candidate added under a fixed node budget, so the probe
    count measures how much of the solution space the candidate
    leaves near the ideal. The candidate leaving the fewest
    solutions wins, with an exact (exhausted) count ranking ahead
    of a probe lower bound. A rank-only guess was measured to
    converge poorly, and a capped exact count could not rank
    candidates on loose rule sets (all tied at the cap), so the
    loop measures density instead of guessing.

    Returns the final rule list and the report. The report's
    ``unique`` is True only when the loop proved exactly one
    solution; otherwise the task is NON-UNIQUE with the reason in
    ``detail``. ``global_only_unique`` is computed at the end for
    a unique task by re-running the check with every ``position``
    rule removed. The loop is bounded by ``max_additions`` and
    the node budgets alone -- never by wall-clock time
    (``loop_time_budget_s`` is accepted for call compatibility
    but never ends the loop; Round 6 determinism, see the module
    docstring).
    """
    rules = list(rules)
    total_nodes = 0
    total_seconds = 0.0
    n_added = 0
    report = None
    while True:
        report = check_uniqueness(
            rules, ideal, width, height, check_alphabet, colors,
            node_budget=node_budget, time_budget_s=time_budget_s)
        total_nodes += report.nodes
        total_seconds += report.seconds
        report.nodes = total_nodes
        report.seconds = total_seconds
        report.n_added = n_added
        report.position_rule_fraction = position_rule_fraction(rules)
        if report.unique:
            break
        if report.method == "unproven":
            report.detail += (f"; giving up after {n_added} added rule(s): "
                              "the exhaustive check itself is infeasible")
            break
        if report.second_solution is None:
            report.detail += f"; giving up after {n_added} added rule(s)"
            break
        if n_added >= max_additions:
            report.detail += (f"; discriminator budget spent "
                              f"({max_additions} added rule(s))")
            break
        ranked = [
            item for item in _discriminator_candidates(
                ideal, report.second_solution, rules, width, height,
                alphabet, colors, shape_kind=shape_kind)
            if forbidden_discriminator_symbol is None
            or not rule_mentions_symbol(
                item[2], forbidden_discriminator_symbol)]
        if not ranked:
            report.detail += (f"; no discriminating rule found after "
                              f"{n_added} added rule(s)")
            break
        # Shortlist: best 2 per rank for ranks 0-2, best 1 per
        # rank for ranks 3-5. Carries the rank, so ties in the
        # measured count break toward the better-ranked (more
        # global) rule, not toward the fastest count. Position
        # candidates are dropped when adding one would make
        # position rules half (or more) of the rule set: the
        # pinning cap (see ``position_add_allowed``). If the
        # shortlist empties, the loop ends non-unique rather
        # than breaching the cap.
        limits = {0: 2, 1: 2, 2: 2, 3: 1, 4: 1, 5: 1}
        seen_rank: Dict[int, int] = {}
        shortlist: List[Tuple[int, Rule]] = []
        for (rank, _ident, rule) in ranked:
            if rule.kind == "position" and not position_add_allowed(rules):
                continue
            if seen_rank.get(rank, 0) < limits.get(rank, 0):
                shortlist.append((rank, rule))
                seen_rank[rank] = seen_rank.get(rank, 0) + 1
        if not shortlist:
            report.detail += (f"; pinning cap: only position rules "
                              f"discriminate and they would be half "
                              f"or more of the rule set after "
                              f"{n_added} added rule(s)")
            break
        # Score each candidate by counting with it added.
        # (No wall-clock cut here: Round 6 determinism -- a
        # time cut mid-scoring picked a different discriminator
        # under load. The probe is bounded by its node budget
        # alone; see the module docstring.)
        best: Optional[Rule] = None
        best_key = None
        for (rank, cand) in shortlist:
            outcome = count_solutions(
                rules + [cand], width, height, check_alphabet, colors,
                cap=_SCORE_CAP, node_budget=_SCORE_NODE_BUDGET,
                ideal=ideal)
            total_nodes += outcome.nodes
            total_seconds += outcome.seconds
            # Density probe (see _SCORE_*): the count is the
            # number of solutions in the first node budget of
            # the ideal-first search. An exact count (search
            # exhausted inside the budget) ranks ahead of a
            # probe count of the same value, because the probe
            # is only a lower bound; among probes, fewer
            # solutions found = stronger cut.
            key = ((0, outcome.count) if outcome.exhausted
                   else (1, outcome.count),
                   rank, outcome.nodes)
            if best_key is None or key < best_key:
                best_key = key
                best = cand
                if outcome.exhausted and outcome.count <= 1:
                    break  # cannot do better than unique
        if best is None:
            report.detail += ("; no discriminator candidate could "
                              "be scored after "
                              f"{n_added} added rule(s)")
            break
        rules.append(best)
        n_added += 1
    assert report is not None
    if report.unique:
        # Pinning proof: does the task stay unique with every
        # position rule removed? If yes, the pinning comes from
        # the global rules, not the positions.
        global_rules = [r for r in rules if r.kind != "position"]
        if global_rules and len(global_rules) < len(rules):
            try:
                sub = check_uniqueness(
                    global_rules, ideal, width, height, check_alphabet,
                    colors, node_budget=node_budget,
                    time_budget_s=time_budget_s)
                report.global_only_unique = bool(sub.unique)
                total_nodes += sub.nodes
                total_seconds += sub.seconds
                report.nodes = total_nodes
                report.seconds = total_seconds
            except Exception:
                report.global_only_unique = False
        elif not global_rules:
            report.global_only_unique = False
        else:
            # No position rules at all: the pinning is global by
            # construction.
            report.global_only_unique = True
    return rules, report


# ---------------------------------------------------------------------------
# Difficulty floor: minimum task strength, measured
# ---------------------------------------------------------------------------


def one_cell_mutants(task: Any) -> List[Drawing]:
    """Every one-cell neighbour of the task's ideal drawing:
    recolour one filled cell, re-symbol one filled cell (in
    unconstrained mode also to a fresh novel symbol), empty one
    filled cell, fill one empty cell. Each mutant differs from the
    ideal in exactly one cell."""
    from .blocks import Drawing as _Drawing

    ideal = task.ideal_drawing
    width, height = ideal.width, ideal.height
    colors = list(task.allowed_colors)
    symbols = list(task.allowed_symbols)
    # Unconstrained mode: a one-cell neighbour may also hold a
    # novel symbol outside the palette (the prompt/scorer allow
    # any symbol), so the floor must test that neighbour too.
    if getattr(task, "symbol_mode", "constrained") == "unconstrained":
        symbols.append(fresh_novel_symbol(
            list(task.allowed_symbols), list(task.rules)))
    spec = {(b.x, b.y): (b.color, b.symbol) for b in ideal.filled_cells()}
    mutants: List[Drawing] = []

    def _build(changed_spec) -> Drawing:
        return _Drawing.from_cells(
            width, height,
            [Block(x=x, y=y, color=c, symbol=s)
             for (x, y), (c, s) in sorted(changed_spec.items())])

    for pos, (color, symbol) in sorted(spec.items()):
        for alt_color in colors:
            if alt_color != color:
                changed = dict(spec)
                changed[pos] = (alt_color, symbol)
                mutants.append(_build(changed))
        for alt_symbol in symbols:
            if alt_symbol != symbol:
                changed = dict(spec)
                changed[pos] = (color, alt_symbol)
                mutants.append(_build(changed))
        changed = dict(spec)
        del changed[pos]
        mutants.append(_build(changed))
    for y in range(height):
        for x in range(width):
            if (x, y) not in spec:
                changed = dict(spec)
                changed[(x, y)] = (colors[0], symbols[0])
                mutants.append(_build(changed))
    return mutants


def difficulty_floor_ok(task: Any) -> Tuple[bool, str, int, Optional[Drawing]]:
    """The measured difficulty floor: at least ``MIN_RULES`` rules,
    at least ``MIN_FILLED_CELLS`` filled cells, and NO one-cell
    neighbour of the ideal is a correct solution (binary verdict
    1.0). The verdict is the criterion, not the economy score: a
    longer rule-satisfying neighbour IS a solution (verdict 1.0)
    even when its economy score is below 1.0, so it must fail
    the floor too.

    Returns (ok, reason, n_mutants_checked, failing_mutant). The
    failing mutant is the first one-cell neighbour with verdict
    1.0, or None when the floor is met (or when it fails on the
    rule / cell counts, where there is no mutant to repair
    against). For a unique task the mutant condition follows from
    uniqueness; for a non-unique task it is checked directly here.
    """
    from .verify import verify_drawing

    if len(task.rules) < MIN_RULES:
        return False, f"only {len(task.rules)} rule(s), floor is {MIN_RULES}", 0, None
    if task.ideal_drawing.n_filled < MIN_FILLED_CELLS:
        return False, (f"only {task.ideal_drawing.n_filled} filled cell(s), "
                       f"floor is {MIN_FILLED_CELLS}"), 0, None
    mutants = one_cell_mutants(task)
    for mutant in mutants:
        result = verify_drawing(task, mutant)
        if result.verdict >= 1.0:
            return False, ("one-cell mutant solves the task "
                           "(verdict 1.0): "
                           f"{mutant.rows_as_text()}"), len(mutants), mutant
    return True, "floor met", len(mutants), None
