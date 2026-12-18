"""Deterministic forced propagation: uniqueness by construction.

This module proves that a rule set admits exactly one drawing --
without enumerating the cell space -- by deterministic fixpoint
iteration over per-cell domains. It is the engine's
construction-based uniqueness prover (Project 2, rebuild-7+),
built for Mohamed's 2026-12-10 order: uniqueness BY CONSTRUCTION
at ANY size, proven, not by exhaustive enumeration (which caps at
25 cells, 49 with tiling).

How it works
-------------
The domain of a cell is a subset of ``{EMPTY}`` union
``colors x symbols``: every value the cell could hold in some
satisfying drawing. Domains start full. Each rule kind gets a
SOUND contracting propagator: it may only remove a value that NO
satisfying drawing can hold at that cell. The propagators are
iterated to a fixpoint (no domain changes in a full pass) or to a
contradiction (some domain empty). If the fixpoint assigns every
cell (all singleton domains) the reconstruction is the unique
satisfying drawing -- every satisfying drawing must lie inside
the domains, and the domains leave exactly one drawing. That is
the proof; the ordered forced-step trace is its certificate.

Polynomial bound
----------------
Each step removes at least one token from at least one domain.
Total tokens are at most ``cells * (1 + |colors| * |symbols|)``,
so the plain fixpoint runs in time polynomial in the grid size
and the alphabet: O(tokens * rules * cells) in the worst case,
and in practice a handful of passes. No search, no enumeration,
no node budget. Timings are recorded by the caller (see
``engine/uniqueness.py``); measured on this machine: a 50x50
propagation task proves in well under a second (see the
manager's report -- numbers are measured per run, never copied
here).

Soundness per rule (the checker semantics in
``engine/rules.py`` that each propagator must match exactly):

* ``position`` -- the cell's domain becomes the single pinned
  token. Sound: the checker requires exactly that token there.
* ``exclusion`` -- every cell in the rectangle becomes EMPTY.
  Sound: the checker requires the rectangle empty.
* ``construction`` (pyramid) -- every pyramid cell loses EMPTY.
  Sound: the checker requires every pyramid cell filled. Cells
  outside the pyramid are unconstrained, and stay so.
* ``symmetry`` -- a cell and its mirror get the INTERSECTION of
  their domains. Sound: the checker is EXACT -- mirror of
  filled must be filled with the same token, mirror of empty
  must be empty -- so any value one side can hold, the other
  side must be able to hold too.
* ``tiling`` -- WEAK arc consistency on shifted pairs: a filled
  token ``v`` at one end is supported only if the other end can
  hold ``v`` or be EMPTY. Sound: the checker only constrains
  pairs of FILLED cells (a filled cell and its filled shifted
  copy must match); an empty shifted cell is NOT a mismatch, so
  tiling never forces a cell to be filled -- and this propagator
  never does either. (A "strong" tiling propagator that forced
  shifted partners filled would be UNSOUND; it is deliberately
  not implemented.)
* ``count`` (target, value, n, op) -- bounds reasoning on the
  number of cells that MUST hold the value (every domain value
  is a matching filled token) and that CAN hold it (some domain
  value is). ``==``: contradiction when the must-count exceeds
  ``n`` or the can-count falls below it; when the can-count
  equals ``n`` every can-cell is forced to the value; when the
  must-count equals ``n`` every other cell loses the value.
  ``>=`` / ``<=`` use the matching one-sided forcings. Sound:
  the counts are exact bounds over all completions.
* ``equal_division`` -- a filled token whose target value is not
  among the listed values is removed everywhere (sound: the
  listed counts sum to the total filled, so an unlisted filled
  token would leave the listed counts short); each listed value
  then propagates as an exact count, and the total filled
  propagates as an exact count over filled-ness (when every
  fillable cell must be filled, EMPTY is removed; when the
  forced-filled count already equals the total, every other
  cell loses its filled tokens).
* ``adjacency_ban`` -- if a cell MUST hold the first side, its
  neighbours lose the second side; if a neighbour MUST hold the
  second side, the cell loses the first side; a first-side token
  is unsupported (removed) when some neighbour MUST hold the
  second side, and symmetrically for second-side tokens. Sound:
  the checker forbids exactly those co-occurrences.
* ``adjacency_require`` -- a first-side token is unsupported
  (removed) when NO neighbour can hold the second side; when a
  cell MUST hold the first side and exactly one neighbour can
  hold the second side, that neighbour is forced to the second
  side. Sound: the checker requires EVERY first-side cell to
  have a second-side neighbour.
* ``percentage`` / ``mixed`` -- NO propagation in v1. Documented
  incompleteness, safe by construction: these rules only lose
  proofs, they never produce a false proof. (Their required
  count depends on the final total, so bounds reasoning here
  would need care; v1 simply does not attempt it.)

Singleton-consistency probing (small grids only)
-------------------------------------------------
Plain arc-consistency is incomplete: some uniquely-solvable
rule sets stall with non-singleton domains (e.g. the 5x5
discriminator-added tasks, seeds 301/204, where the forcing
runs through the INTERACTION of counts and adjacency). For
grids of at most ``_PROBE_MAX_CELLS`` cells, a stalled fixpoint
is followed by sound probing: for a non-singleton cell and a
token ``v`` in its domain, assume the cell holds ``v`` and run
the plain fixpoint; if that derives a contradiction, ``v`` is
impossible in every satisfying drawing (the fixpoint is sound),
so ``v`` is removed and the fixpoint re-runs. Probing only ever
removes refuted values, so it cannot prove a non-unique rule
set: any second solution survives every probe. Probing is
bounded by a probe budget (``_PROBE_BUDGET`` fixpoints per
call); exhausting it means "stalled", never a guess. Larger
grids use the plain fixpoint only: the construction families in
``engine/drawing.py`` are designed to force by the plain
fixpoint, and probing a 50x50 grid would be unaffordable.

What "proven" means here -- and what it does not
-------------------------------------------------
``prove_unique`` returns "proven" only when the fixpoint
assigns every cell AND the reconstruction satisfies ALL rules
(checked with the ONE rule checker, ``engine.rules``) AND
equals the ideal. That is constructive witness + checker
verification: the ideal is the generator's constructed witness,
and the propagator proves no other drawing satisfies the rules
within the passed alphabets. It is NOT a Lean theorem about
the Python code, and it is NOT a claim that the description
text is the proven-shortest possible text (general exact
minimality was refuted in the old project; the engine's
reference text is the best KNOWN text, not a proven minimum).
No "proven shortest" / "proven minimal" claim is made anywhere
in this module.

Coverage / honest limits
-------------------------
* Covered by propagation: position, exclusion, construction,
  symmetry, tiling (weak), count, equal_division,
  adjacency_ban, adjacency_require.
* NOT propagated: percentage, mixed (v1 incompleteness).
* The propagator is incomplete in general: some uniquely
  solvable tasks stall. Incompleteness is a limit of the
  prover, not of the puzzles.
* Propagation proves uniqueness within the passed alphabets
  (the same universe the exhaustive enumerator in
  ``engine/uniqueness.py`` uses). It does not cover symbol
  tokens outside the passed alphabet.
* Extreme irregular shapes (random-walk blobs, O(area)
  entropy) have no structure for the propagator to exploit;
  pinning one per-cell would be transcription, and content
  rules alone stall with 0 cells forced (measured at
  13x13/25x25/50x50; a same-size different blob satisfies the
  same content rules). Propagation proves uniqueness for the
  structured (symmetry / tiling / pyramid) families and for
  the bounded-irregularity family (random-walk skyline + k
  parity-balanced holes/protrusions, checkerboard fill forced
  by adjacency bans + position seeds, complement covered by
  O(width + k) exclusion rectangles) at any size; extreme
  irregular uniqueness at large sizes stays unproven.

This module is pure and deterministic: no I/O, no randomness,
no model calls, no fabricated data. It imports only
``engine/blocks.py`` and ``engine/rules.py``.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

try:  # normal case: imported as engine.propagate
    from .blocks import Block, Drawing
    from .program import Rule
    from .rules import (
        _cells_in_direction,
        _coerce_rule,
        _pyramid_cells,
        check_rules,
    )
except ImportError:  # loaded as a top-level module
    from engine.blocks import Block, Drawing  # type: ignore[no-redef]
    from engine.program import Rule  # type: ignore[no-redef]
    from engine.rules import (  # type: ignore[no-redef]
        _cells_in_direction,
        _coerce_rule,
        _pyramid_cells,
        check_rules,
    )

__all__ = [
    "PropagationResult",
    "propagate",
    "prove_unique",
    "PROBE_MAX_CELLS",
    "PROBE_BUDGET",
]

#: Probing (singleton consistency) runs only on grids up to this
#: many cells. Larger grids use the plain fixpoint only; the
#: construction families are designed to force by the plain
#: fixpoint, and probing a large grid would be unaffordable.
PROBE_MAX_CELLS = 25

#: Maximum probe fixpoints per propagate() call. Exhausting the
#: budget means "stalled", never a guess.
PROBE_BUDGET = 4000

_EMPTY_BIT = 1  # bit 0 of a domain mask = EMPTY


class _Contradiction(Exception):
    """A domain became empty: no satisfying drawing exists under
    the (sound) propagators. On a valid task this must never
    happen -- the ideal satisfies every rule -- so a
    contradiction is a propagator bug, reported as
    status="contradiction", never hidden."""


@dataclass
class PropagationResult:
    """Result of :func:`propagate` / :func:`prove_unique`.

    ``status`` is "proven" (the fixpoint assigns every cell;
    for :func:`prove_unique` the reconstruction also satisfies
    every rule and equals the ideal), "stalled" (the fixpoint
    ran out of sound forcings with non-singleton domains left),
    or "contradiction" (a domain emptied -- on a valid task a
    propagator bug). ``assignment`` is the reconstructed drawing
    when proven, else None. ``steps`` is the ordered forced-step
    trace -- the certificate -- and ``n_steps`` is its length.
    ``cells_forced`` counts singleton domains at the end;
    ``cells_total`` is the grid size.
    """

    status: str
    assignment: Optional[Drawing] = None
    steps: List[str] = field(default_factory=list)
    n_steps: int = 0
    cells_forced: int = 0
    cells_total: int = 0


# ---------------------------------------------------------------------------
# Token universe and domain masks
# ---------------------------------------------------------------------------


def _token_list(colors: Sequence[str],
                symbols: Sequence[str]) -> List[Optional[Tuple[str, str]]]:
    """The domain tokens in deterministic order: EMPTY first,
    then every (colour, symbol) pair, colours outer."""
    tokens: List[Optional[Tuple[str, str]]] = [None]
    for color in colors:
        for symbol in symbols:
            tokens.append((color, symbol))
    return tokens


def _popcount(mask: int) -> int:
    return bin(mask).count("1")


def _iter_bits(mask: int):
    """Bit positions set in ``mask``, lowest first."""
    while mask:
        lowest = mask & (-mask)
        yield lowest.bit_length() - 1
        mask ^= lowest


# ---------------------------------------------------------------------------
# Compiled rules
# ---------------------------------------------------------------------------


def _side_mask(side: str, tokens: List[Optional[Tuple[str, str]]],
               token_bit: Dict[Optional[Tuple[str, str]], int]) -> int:
    """Bitmask of filled tokens matching an adjacency side
    (``color:X`` or ``symbol:Y``)."""
    kind, _, value = side.partition(":")
    mask = 0
    for token in tokens:
        if token is None:
            continue
        pick = token[0] if kind == "color" else token[1]
        if pick == value:
            mask |= token_bit[token]
    return mask


def _target_mask(target: str, value: str,
                 tokens: List[Optional[Tuple[str, str]]],
                 token_bit: Dict[Optional[Tuple[str, str]], int]) -> int:
    """Bitmask of filled tokens whose ``target`` attribute equals
    ``value``."""
    mask = 0
    for token in tokens:
        if token is None:
            continue
        pick = token[0] if target == "color" else token[1]
        if pick == value:
            mask |= token_bit[token]
    return mask


class _Propagator:
    """The fixpoint engine: domains as integer bitmasks, one
    compiled rule list, iterated to a fixpoint."""

    def __init__(self, rules: Sequence[Rule], width: int, height: int,
                 colors: Sequence[str], symbols: Sequence[str]):
        self.width = int(width)
        self.height = int(height)
        self.n_cells = self.width * self.height
        self.colors = list(colors)
        self.symbols = list(symbols)
        self.tokens = _token_list(self.colors, self.symbols)
        self.token_bit = {t: (1 << i) for i, t in enumerate(self.tokens)}
        self.full_mask = (1 << len(self.tokens)) - 1
        self.filled_mask = self.full_mask & ~_EMPTY_BIT
        self.domains: List[int] = [self.full_mask] * self.n_cells
        self.steps: List[str] = []
        self.collect_steps = True
        self.rules = [_coerce_rule(r) for r in rules]
        self.compiled = [self._compile(rule) for rule in self.rules]

    # -- cell helpers -------------------------------------------------

    def _idx(self, x: int, y: int) -> int:
        return y * self.width + x

    def _xy(self, idx: int) -> Tuple[int, int]:
        return (idx % self.width, idx // self.width)

    def _token_name(self, token: Optional[Tuple[str, str]]) -> str:
        if token is None:
            return "empty"
        return f"{token[0]}={token[1]}"

    def _restrict(self, idx: int, new_mask: int, reason: str) -> bool:
        """Intersect a domain with ``new_mask``. Raises
        _Contradiction on an empty domain. Returns True iff the
        domain changed (and logs one certificate step)."""
        old = self.domains[idx]
        new = old & new_mask
        if new == 0:
            raise _Contradiction(
                f"cell {self._xy(idx)} emptied by {reason}")
        if new == old:
            return False
        self.domains[idx] = new
        if self.collect_steps:
            x, y = self._xy(idx)
            self.steps.append(
                f"{reason}: cell ({x},{y}) restricted to "
                f"{_popcount(new)} value(s)")
        return True

    def _remove(self, idx: int, mask: int, reason: str) -> bool:
        """Remove ``mask`` from a domain. Raises _Contradiction
        on an empty domain. Returns True iff changed."""
        return self._restrict(idx, self.full_mask & ~mask, reason)

    # -- compilation --------------------------------------------------

    def _compile(self, rule: Rule):
        kind = rule.kind
        if kind == "position":
            idx = self._idx(int(rule.get("x")), int(rule.get("y")))
            bit = self.token_bit[(rule.get("color"), rule.get("symbol"))]
            return ("position", idx, bit, f"position ({rule.get('x')},{rule.get('y')})={rule.get('color')}:{rule.get('symbol')}")
        if kind == "exclusion":
            cells = tuple(
                self._idx(x, y)
                for y in range(int(rule.get("y0")), int(rule.get("y1")) + 1)
                for x in range(int(rule.get("x0")), int(rule.get("x1")) + 1)
                if 0 <= x < self.width and 0 <= y < self.height)
            return ("exclusion", cells,
                    f"exclusion ({rule.get('x0')},{rule.get('y0')})-({rule.get('x1')},{rule.get('y1')})")
        if kind == "construction":
            cells = tuple(
                self._idx(x, y)
                for (x, y) in _pyramid_cells(
                    int(rule.get("apex_x")), int(rule.get("apex_y")),
                    int(rule.get("rows")))
                if 0 <= x < self.width and 0 <= y < self.height)
            return ("construction", cells,
                    f"construction pyramid apex=({rule.get('apex_x')},{rule.get('apex_y')}) rows={rule.get('rows')}")
        if kind == "symmetry":
            axis = rule.get("axis")
            axes = ("vertical", "horizontal") if axis == "both" else (axis,)
            pairs = []
            seen = set()
            for y in range(self.height):
                for x in range(self.width):
                    for ax in axes:
                        mx = self.width - 1 - x if ax == "vertical" else x
                        my = self.height - 1 - y if ax == "horizontal" else y
                        a, b = self._idx(x, y), self._idx(mx, my)
                        if a != b and (b, a) not in seen:
                            pairs.append((a, b))
                            seen.add((a, b))
            return ("symmetry", tuple(pairs), f"symmetry {axis}")
        if kind == "tiling":
            px, py = int(rule.get("period_x")), int(rule.get("period_y"))
            pairs = []
            seen = set()
            for y in range(self.height):
                for x in range(self.width):
                    for (ox, oy) in ((px, 0), (0, py), (px, py)):
                        nx, ny = x + ox, y + oy
                        if 0 <= nx < self.width and 0 <= ny < self.height:
                            a, b = self._idx(x, y), self._idx(nx, ny)
                            if (a, b) not in seen:
                                pairs.append((a, b))
                                seen.add((a, b))
            return ("tiling", tuple(pairs),
                    f"tiling period=({px},{py})")
        if kind == "count":
            mask = _target_mask(rule.get("target"), rule.get("value"),
                                self.tokens, self.token_bit)
            return ("count", mask, int(rule.get("n")), rule.get("op"),
                    f"count {rule.get('target')}={rule.get('value')} {rule.get('op')} {rule.get('n')}")
        if kind == "equal_division":
            target = rule.get("target")
            values = rule.get("values").split(",")
            each = int(rule.get("each"))
            masks = tuple(_target_mask(target, v, self.tokens,
                                       self.token_bit)
                          for v in values)
            return ("equal_division", masks, each, len(values) * each,
                    f"equal_division {target} {values} each={each}")
        if kind in ("adjacency_ban", "adjacency_require"):
            first_mask = _side_mask(rule.get("first"), self.tokens,
                                    self.token_bit)
            second_mask = _side_mask(rule.get("second"), self.tokens,
                                     self.token_bit)
            direction = rule.get("direction")
            radius = int(rule.get("radius"))
            neighbours = tuple(
                tuple(self._idx(nx, ny) for (nx, ny) in
                      _cells_in_direction(self.width, self.height, x, y,
                                          radius, direction))
                for y in range(self.height) for x in range(self.width))
            return (kind, first_mask, second_mask, neighbours,
                    f"{kind} {rule.get('first')} -> {rule.get('second')} "
                    f"{direction} r{radius}")
        if kind in ("percentage", "mixed"):
            # No propagation in v1 (documented incompleteness).
            return ("nop", f"{kind} (not propagated in v1)")
        raise ValueError(f"no propagator for rule kind {kind!r}")

    # -- per-rule propagators (each sound, contracting) ---------------

    def _prop_count(self, match_mask: int, n: int, op: str,
                    label: str) -> bool:
        """Exact count bounds over must/can cells. Shared by
        count and equal_division."""
        changed = False
        must = 0
        can = 0
        can_cells = []
        for idx, dom in enumerate(self.domains):
            if dom & ~match_mask == 0 and dom & match_mask:
                # Every remaining value is a matching filled token.
                must += 1
                can += 1
                can_cells.append(idx)
            elif dom & match_mask:
                can += 1
                can_cells.append(idx)
        if op == "==":
            if must > n or can < n:
                raise _Contradiction(f"{label}: must={must} can={can}")
            if can == n:
                # Every can-cell must hold the value.
                for idx in can_cells:
                    changed |= self._restrict(idx, match_mask, label)
            if must == n:
                # No other cell may hold the value.
                for idx, dom in enumerate(self.domains):
                    if dom & match_mask and not (
                            dom & ~match_mask == 0 and dom & match_mask):
                        changed |= self._remove(idx, match_mask, label)
        elif op == ">=":
            if can < n:
                raise _Contradiction(f"{label}: can={can} < {n}")
            if can == n:
                for idx in can_cells:
                    changed |= self._restrict(idx, match_mask, label)
        elif op == "<=":
            if must > n:
                raise _Contradiction(f"{label}: must={must} > {n}")
            if must == n:
                for idx, dom in enumerate(self.domains):
                    if dom & match_mask and not (
                            dom & ~match_mask == 0 and dom & match_mask):
                        changed |= self._remove(idx, match_mask, label)
        else:
            raise ValueError(f"unknown comparison op {op!r}")
        return changed

    def _prop_total_filled(self, total: int, label: str) -> bool:
        """Exact total-filled bounds (equal_division)."""
        changed = False
        must_filled = 0
        can_filled = 0
        for idx, dom in enumerate(self.domains):
            if dom & _EMPTY_BIT == 0:
                must_filled += 1
                can_filled += 1
            elif dom & self.filled_mask:
                can_filled += 1
        if must_filled > total or can_filled < total:
            raise _Contradiction(
                f"{label}: filled must={must_filled} can={can_filled} "
                f"total={total}")
        if can_filled == total:
            # Every fillable cell must be filled.
            for idx, dom in enumerate(self.domains):
                if dom & _EMPTY_BIT and dom & self.filled_mask:
                    changed |= self._remove(idx, _EMPTY_BIT, label)
        if must_filled == total:
            # Every other cell must be empty.
            for idx, dom in enumerate(self.domains):
                if dom & _EMPTY_BIT and dom & self.filled_mask:
                    changed |= self._restrict(idx, _EMPTY_BIT, label)
        return changed

    def _prop_one(self, entry) -> bool:
        kind = entry[0]
        if kind == "position":
            _, idx, bit, label = entry
            return self._restrict(idx, bit, label)
        if kind == "exclusion":
            _, cells, label = entry
            changed = False
            for idx in cells:
                changed |= self._restrict(idx, _EMPTY_BIT, label)
            return changed
        if kind == "construction":
            _, cells, label = entry
            changed = False
            for idx in cells:
                changed |= self._remove(idx, _EMPTY_BIT, label)
            return changed
        if kind == "symmetry":
            _, pairs, label = entry
            changed = False
            for (a, b) in pairs:
                inter = self.domains[a] & self.domains[b]
                if inter == 0:
                    raise _Contradiction(
                        f"{label}: mirror cells {self._xy(a)} / "
                        f"{self._xy(b)} share no value")
                changed |= self._restrict(a, inter, label)
                changed |= self._restrict(b, inter, label)
            return changed
        if kind == "tiling":
            _, pairs, label = entry
            changed = False
            for (a, b) in pairs:
                # Weak arc consistency: a filled token v at one
                # end is supported only if the other end can hold
                # v or be empty. EMPTY is always supported.
                for (src, dst) in ((a, b), (b, a)):
                    dom_src = self.domains[src]
                    dom_dst = self.domains[dst]
                    bad = 0
                    for bit_pos in _iter_bits(dom_src & self.filled_mask):
                        bit = 1 << bit_pos
                        if not (dom_dst & bit) and not (dom_dst & _EMPTY_BIT):
                            bad |= bit
                    if bad:
                        changed |= self._remove(src, bad, label)
            return changed
        if kind == "count":
            _, mask, n, op, label = entry
            return self._prop_count(mask, n, op, label)
        if kind == "equal_division":
            _, masks, each, total, label = entry
            changed = False
            # No filled token may hold an unlisted target value.
            listed = 0
            for mask in masks:
                listed |= mask
            unlisted_filled = self.filled_mask & ~listed
            if unlisted_filled:
                for idx in range(self.n_cells):
                    if self.domains[idx] & unlisted_filled:
                        changed |= self._remove(idx, unlisted_filled, label)
            for mask in masks:
                changed |= self._prop_count(mask, each, "==", label)
            changed |= self._prop_total_filled(total, label)
            return changed
        if kind in ("adjacency_ban", "adjacency_require"):
            _, first_mask, second_mask, neighbours, label = entry
            changed = False
            for idx, dom in enumerate(self.domains):
                must_first = (dom & ~first_mask == 0
                              and bool(dom & first_mask))
                if kind == "adjacency_ban":
                    # A must-first cell forbids second tokens on
                    # every neighbour; a must-second neighbour
                    # forbids first tokens here.
                    if must_first:
                        for nb in neighbours[idx]:
                            if self.domains[nb] & second_mask:
                                changed |= self._remove(
                                    nb, second_mask, label)
                    # Support: a first token here is impossible
                    # when some neighbour MUST hold the second
                    # side; a second token at a neighbour is
                    # impossible when this cell MUST hold the
                    # first side (handled by the must-first
                    # removal above, and symmetrically when the
                    # neighbour is processed as the first cell).
                    bad_first = 0
                    for bit_pos in _iter_bits(dom & first_mask):
                        bit = 1 << bit_pos
                        for nb in neighbours[idx]:
                            ndom = self.domains[nb]
                            if ndom & ~second_mask == 0 and ndom & second_mask:
                                bad_first |= bit
                                break
                    if bad_first:
                        changed |= self._remove(idx, bad_first, label)
                else:  # adjacency_require
                    # Support: a first token here needs some
                    # neighbour that CAN hold the second side.
                    can_second = [nb for nb in neighbours[idx]
                                  if self.domains[nb] & second_mask]
                    if dom & first_mask and not can_second:
                        changed |= self._remove(idx, first_mask, label)
                    elif must_first and len(can_second) == 1:
                        # Exactly one neighbour can supply the
                        # required second side: force it.
                        nb = can_second[0]
                        changed |= self._restrict(nb, second_mask, label)
            return changed
        if kind == "nop":
            return False
        raise ValueError(f"unknown compiled rule {kind!r}")

    # -- fixpoint -----------------------------------------------------

    def fixpoint(self) -> str:
        """Iterate all propagators until no domain changes.
        Returns "proven" (all singleton), "stalled", or raises
        _Contradiction."""
        while True:
            changed = False
            for entry in self.compiled:
                changed |= self._prop_one(entry)
            if not changed:
                break
        if all(_popcount(d) == 1 for d in self.domains):
            return "proven"
        return "stalled"

    def reconstruction(self) -> Drawing:
        """The drawing named by the (all-singleton) domains."""
        blocks = []
        for idx, dom in enumerate(self.domains):
            if dom == _EMPTY_BIT:
                continue
            bits = list(_iter_bits(dom))
            assert len(bits) == 1
            token = self.tokens[bits[0]]
            assert token is not None
            x, y = self._xy(idx)
            blocks.append(Block(x=x, y=y, color=token[0], symbol=token[1]))
        return Drawing.from_cells(self.width, self.height, blocks)

    def cells_forced(self) -> int:
        return sum(1 for d in self.domains if _popcount(d) == 1)


def _result_from(prop: _Propagator, status: str) -> PropagationResult:
    assignment = None
    if status == "proven":
        assignment = prop.reconstruction()
    return PropagationResult(
        status=status,
        assignment=assignment,
        steps=list(prop.steps),
        n_steps=len(prop.steps),
        cells_forced=prop.cells_forced(),
        cells_total=prop.n_cells,
    )


def propagate(rules: Sequence[Rule], width: int, height: int,
              colors: Sequence[str],
              symbols: Sequence[str],
              *, probe: bool = True) -> PropagationResult:
    """Deterministic fixpoint propagation over per-cell domains.

    Returns a :class:`PropagationResult` with status "proven"
    (the fixpoint assigns every cell -- the reconstruction is
    then the unique satisfying drawing within the passed
    alphabets), "stalled" (sound forcings exhausted with
    non-singleton domains left), or "contradiction" (a domain
    emptied -- on a valid task a propagator bug; the ideal
    satisfies every rule, so the rule set is satisfiable).
    Every propagator is sound and contracting (see the module
    docstring); percentage/mixed rules contribute nothing.
    ``probe=False`` skips the singleton-consistency probing
    (plain fixpoint only); ``engine.uniqueness.check_uniqueness``
    uses that for its fast pre-pass, where exhaustive
    enumeration is the decider on small grids.
    """
    if int(width) <= 0 or int(height) <= 0:
        raise ValueError(f"grid size must be positive, got {width}x{height}")
    if not colors or not symbols:
        raise ValueError("colours and symbols must be non-empty")
    prop = _Propagator(rules, width, height, colors, symbols)
    try:
        status = prop.fixpoint()
    except _Contradiction:
        return _result_from(prop, "contradiction")
    if status == "proven":
        return _result_from(prop, "proven")
    # Stalled: sound singleton-consistency probing on small grids.
    if probe and prop.n_cells <= PROBE_MAX_CELLS:
        status = _probe(prop)
        return _result_from(prop, status)
    return _result_from(prop, "stalled")


def _probe(prop: _Propagator) -> str:
    """Singleton-consistency probing on a stalled small grid.

    For each non-singleton cell and each token in its domain,
    assume the token and run the plain fixpoint silently; a
    contradiction refutes the token (sound: the fixpoint only
    removes values no satisfying drawing can hold), so the token
    is removed from the real domain and the real fixpoint
    re-runs. Returns "proven" / "stalled", or raises
    _Contradiction if the real fixpoint contradicts. Bounded by
    _PROBE_BUDGET probe fixpoints; exhausting it means
    "stalled", never a guess. Probe results are never adopted
    as assignments -- only refutations are kept.
    """
    probes = [0]

    def _silent_fixpoint(domains: List[int]) -> str:
        """Fixpoint on a scratch copy; returns "proven" /
        "stalled" / "contradiction" without touching steps."""
        saved_domains = prop.domains
        saved_steps = prop.steps
        saved_collect = prop.collect_steps
        prop.domains = list(domains)
        prop.steps = []
        prop.collect_steps = False
        try:
            return prop.fixpoint()
        except _Contradiction:
            return "contradiction"
        finally:
            prop.domains = saved_domains
            prop.steps = saved_steps
            prop.collect_steps = saved_collect

    while True:
        if all(_popcount(d) == 1 for d in prop.domains):
            return "proven"
        removed_any = False
        # Most-constrained cells first: fewest domain values,
        # then row-major -- deterministic.
        order = sorted(
            (idx for idx, d in enumerate(prop.domains)
             if _popcount(d) > 1),
            key=lambda i: (_popcount(prop.domains[i]), i))
        for idx in order:
            if probes[0] >= PROBE_BUDGET:
                return "stalled"
            # The domain may have shrunk since the order was built.
            if _popcount(prop.domains[idx]) <= 1:
                continue
            for bit_pos in list(_iter_bits(prop.domains[idx])):
                if probes[0] >= PROBE_BUDGET:
                    return "stalled"
                if _popcount(prop.domains[idx]) <= 1:
                    break
                bit = 1 << bit_pos
                if not (prop.domains[idx] & bit):
                    continue
                probes[0] += 1
                trial = list(prop.domains)
                trial[idx] = bit
                outcome = _silent_fixpoint(trial)
                if outcome == "contradiction":
                    token = prop.tokens[bit_pos]
                    x, y = prop._xy(idx)
                    prop._remove(idx, bit,
                                 f"probe: cell ({x},{y}) cannot be "
                                 f"{prop._token_name(token)}")
                    removed_any = True
                    # Re-run the real fixpoint after a refutation.
                    try:
                        status = prop.fixpoint()
                    except _Contradiction:
                        raise
                    if status == "proven":
                        return "proven"
                    break  # restart the scan from the top
            if removed_any:
                break
        if not removed_any:
            return "stalled"


def prove_unique(rules: Sequence[Rule], ideal: Drawing,
                 width: int, height: int,
                 colors: Sequence[str],
                 symbols: Sequence[str],
                 *, probe: bool = True) -> PropagationResult:
    """Prove a rule set admits exactly one drawing (the ideal)
    by propagation.

    Runs :func:`propagate` (with singleton-consistency probing
    unless ``probe=False``); status "proven" ONLY if the
    fixpoint assigns every cell AND the reconstruction satisfies
    ALL rules (the ONE rule checker) AND equals the ideal.
    Otherwise "stalled" (fixpoint incomplete -- the task may
    still be unique, this prover just cannot show it) or
    "contradiction" (should never happen on a valid task: the
    ideal satisfies every rule, so a contradiction is a bug in
    a propagator -- reported, not hidden). "Proven" here is
    constructive witness + checker verification, not a Lean
    theorem about the Python code.
    """
    result = propagate(rules, width, height, colors, symbols,
                       probe=probe)
    if result.status != "proven":
        return result
    assert result.assignment is not None
    bad = [r for r in check_rules(rules, result.assignment)
           if not r.satisfied]
    if bad or result.assignment != ideal:
        # The fixpoint proved a unique drawing, but it is not
        # the ideal (or it fails a rule): this rule set does not
        # prove the IDEAL unique. Report "stalled", not "proven".
        return PropagationResult(
            status="stalled",
            assignment=None,
            steps=result.steps,
            n_steps=result.n_steps,
            cells_forced=result.cells_forced,
            cells_total=result.cells_total,
        )
    return result
