"""Shortcut audit: make the no-shortcut CONDITION checkable per run.

The unconditional "score measures GI" is REFUTED (Lean): a score
can be inflated by memorized patterns and narrow skills. The
engine therefore does not ASSUME the condition -- it MEASURES it,
per task, per run, and reports the measurement WITH the score:

* FRESH tasks: the generator issues a fresh random task every
  time (see ``engine.drawing.generate_task``); nothing here
  reuses a task. Freshness is the generator's job; this module
  states it and never caches a task.
* GLOBAL-PLANNING rules: ``has_global_planning_rule`` labels
  whether a task contains at least one rule no local shortcut
  can satisfy (counts, percentages, divisions, tilings,
  symmetry, constructions). A task with no such rule is
  shortcut-exposed by construction, and the audit says so.
* SHORTCUT BASELINES (``audit_task``): nine concrete strategies
  that use NO global planning and NEVER read the ideal run on
  every task, and their verdict + closeness are reported alongside
  any model's score:
    - GREEDY LOCAL: fill cells one by one, satisfying only
      local constraints (position pins, exclusion rectangles,
      adjacency bans against already-placed cells). Global rules
      are never consulted. A position pin is NEVER dropped: pins
      are placed unconditionally (a pin that conflicts with a ban
      is placed and the BAN is the rule that fails, visibly).
    - MEMORIZED TEMPLATE: the most common shape of the task's
      shape family (a centred cross for cross tasks, ...),
      drawn in the task's first colour/symbol, without reading
      the rules at all. Irregular shapes have no memorized
      template; the fallback is the generic centred cross.
    - LOCAL SEARCH: the verification team's own local-search
      shortcuts, run verbatim as a baseline -- a rule-maximising
      greedy fill plus single-cell repair passes (S1), and a
      row-major beam search of width 4 by rules satisfied (S2).
      This baseline READS the rules (it hill-climbs on rules
      satisfied) but plans only locally -- one cell at a time, no
      whole-drawing plan, no backtracking beyond single-cell
      repair -- and it never reads the ideal. It exists because
      the Round 3 audit UNDER-MEASURED shortcut capture: local
      search beat the two weak baselines in rules on 3/5 probed
      tasks, so the audit now contains those strategies instead
      of being beaten by them.
    - LOOKAHEAD+REPAIR (Round 5): the verification team's
      1-step-lookahead fill (at each cell, try the top 3
      candidates by immediate rules satisfied and keep the one
      whose best next-cell continuation scores highest) plus
      single-cell repair passes. It exists because the Round 4
      audit UNDER-MEASURED shortcut capture again: lookahead+
      repair scored 17/19 rules on fresh seed 317 vs the audit's
      best 16/19, so the audit now contains that strategy too.
    - BEAM-8 (Round 5): row-major beam search of width 8 by
      rules satisfied -- the wider beam of the same family as
      S2. It exists because red R26c proved beam-8 solves W4
      ([NotHas 1, CountEq 4], n=5) in the Bool model while
      beam-4 misses it, and the engine's own beam-8 also solves
      the verification team's W4 engine port (exclusion on
      (1,0) + count # == 4, 5x1) while the engine's beam-4
      scores 1/2 there.
    - BEAM-16 (Round 7): row-major beam search of width 16 by
      rules satisfied -- the wider beam of the same family as
      S2. It exists because verification's Round 6 fresh-seed
      sweep found seed 402 (5x5 ring, 4 rules) where beam-16
      scores 3/4 while the 7-baseline audit best was 2/4: the
      audit under-measured a shortcut-solvable task on a fresh
      seed, so the audit now contains that width instead of
      being beaten by it.
    - BEAM-20 (Round 7): row-major beam search of width 20 by
      rules satisfied. It exists for the same seed-402 miss:
      beam-20 SOLVES seed 402 (4/4) while the 7-baseline audit
      best was 2/4. The class boundary moves to widths <= 20
      (see THE CLASS BOUNDARY, NAMED, below); the move is a
      width parameter, not a principle -- red §R33 proves no
      finite width set closes beam misses in principle.
    - BEAM-4+REPAIR (Round 5): the S2 beam-4 drawing repaired
      by single-cell repair passes -- the verification team's
      X3 strategy (beam-4 seeded repair). It exists so the
      audit dominates the beam+repair combination, not just
      its parts.
    - EXHAUSTIVE SEARCH (Round 5): depth-first search over
      complete drawings in fixed candidate order, within a
      node budget (3000 complete drawings evaluated; early
      exit on a full solution). Width-free: no beam prunes
      anything, so on tasks whose whole candidate tree fits
      the budget it finds the best drawing there is -- it
      solves W4 (24 leaves) outright. On large tasks the
      budget caps it and it returns the best drawing found
      within the budget, which is usually weak; the budget
      is the honest limit, recorded here, not hidden.
  ``shortcut_gain`` is the best baseline's share of the rules
  (rules satisfied / rules total). A model whose score equals
  the shortcut baseline is flagged by ``flag_model`` -- it did
  no better than a strategy with no global planning, so its
  score is not celebrated as intelligence.
* THE GAIN AGGREGATION (Round 6 -- THE single definition for
  the whole project, stated here and referenced everywhere
  else; there is NO second aggregation in the engine):
    - PER-TASK gain: the MAX over the nine baselines of the
      rules share (rules satisfied / rules total), each share
      in [0,1]. Computed once, in ``baseline_rule_shares`` /
      ``audit_task`` (``ShortcutAudit.shortcut_gain``).
    - FAMILY gain: the SUM over tasks of the per-task gains
      (``family_audit_gain``). A family total in the same units
      as a summed spec (each task's spec <= its own audit gain,
      summed) -- this is the threshold g for premise X in
      ``engine/held_out.py`` (``measure_held_out`` calls
      ``family_audit_gain``; it computes no aggregation of its
      own).
  Max-of-sums (the BEST baseline's total over the family) is
  NOT used anywhere: it disagrees with sum-of-maxes -- witness
  gains (1,0)/(0,1) give sum-of-maxes 2, max-of-sums 1, so a
  measured spec of 3/2 passes the engine's X and fails a
  max-of-sums keystone (verification Round 5 §H2). The Bridge
  must be checked against the summed form. See
  ``tests/test_shortcut_audit.py::TestGainAggregation`` for the
  witness reproduced on real engine tasks.
  THE BOUNDARY, EXACT (Round 7 -- red §R31, ``red6_fix_boundary``,
  ``lean/RedCounterexamples.lean``): sum-of-maxes EQUALS
  max-of-sums IFF one baseline dominates pointwise -- its
  per-task gain is >= every other baseline's on EVERY task.
  The fix is free exactly when the audit's per-task winner
  never varies; the moment the winner varies across tasks, the
  two aggregations separate and sum-of-maxes credits more than
  any single baseline achieves.
  THE LOOSENING, QUANTIFIED (Round 7 -- red §R31,
  ``red6_fix_loosens_unbounded``, ``red6_sumMax_frankenstein``):
  for EVERY K >= 1 there is a measured spec K+1/2 that PASSES
  the sum-of-maxes threshold 2K and FAILS the max-of-sums
  threshold K; each baseline totals K while the audit credits
  2K -- NO single baseline achieves what the audit reports.
  The credited gain is the gain of a committee that exists only
  task by task, never as one procedure. The gap 2K - K = K
  grows WITHOUT BOUND with the family: the fix loosens
  unboundedly. The K = 1 case is the §H2 witness (gains
  (1,0)/(0,1), spec 3/2). DECISION (coordinator, Round 7,
  binding): KEEP sum-of-maxes as the ONE aggregation
  everywhere -- no third formula change in three rounds. The
  pin must be honest in sum-of-maxes units with the loosening
  stated here, not hidden. See
  ``tests/test_shortcut_audit.py::TestR31Loosening`` for the
  witness gains, the K = 1..5 scaling, and the dominance
  boundary reproduced on real engine tasks.
* THE GAIN'S NAMED STRATEGY CLASS (Round 5 restatement,
  Round 6 boundary, Round 7 widths, exact): the gain bounds shortcut capture
  by EXACTLY the nine baseline drawings above -- greedy-local,
  memorized-template, local-search (S1 repair + beam-4),
  lookahead+repair, beam-8, beam-16, beam-20, beam-4+repair,
  exhaustive-with-budget-3000. It is a LOWER BOUND on what
  shortcuts can capture, never a complete bound: a strategy
  outside the class can in principle beat it -- Lean proves no
  finite baseline set is complete (red R21 / AuditConditional
  §B). A miss outside the class is a miss the audit does not
  claim to cover; a miss INSIDE the class is an audit bug. The
  class is named here, in the module docstring, and in
  ``research/radical-engine-design.md`` §9, so the claim is
  checkable: ``test_gain_is_exactly_the_named_class`` asserts
  the gain equals the max over exactly these nine drawings.
* THE CLASS BOUNDARY, NAMED (Round 6 -- red §R29, measured in
  the engine in ``tests/test_shortcut_audit.py``; Round 7 --
  widths extended to 20, red §R33 limitation added):
    - BEAM WIDTH: the class contains beam-4 (inside
      local-search), beam-8, beam-16 and beam-20, nothing wider.
      Beam width is NON-MONOTONE (R29e, reproduced in the
      engine: beam-1 SOLVES ([Has 2, CountEq 2], 4) while
      beam-2 MISSES it), and EVERY width has a witness it
      misses (R29f: beam-(2^p) misses ([CountEq (p+2)], p+2);
      R29d, CLOSED in Round 7: beam-8 misses W8 while beam-16
      solves it -- and beam-16 IS a landed baseline now, so
      the audit catches W8; see ``TestSeed402Fixed`` for the
      fresh-seed miss that moved the boundary to 20). The gain
      is still monotone in the baseline SET -- adding a
      baseline never lowers it -- even though width is not
      monotone; the audit takes the max over the widths it
      contains, so a narrower beam solving what a wider one
      misses is still caught.
    - PROVED LIMITATION (Round 7 -- red §R33,
      ``red6_beam_width_general_n``): for EVERY width w >= 1
      and EVERY size n >= 2 with w < 2^(n-1), there exists a
      task beam-w misses while brute force solves it
      ([CountEq n], n). NO finite width set closes this in
      principle: adding beam-16 and beam-20 moves the boundary,
      it does not remove it. The boundary is a width parameter,
      not a principle -- the next fresh seed can always exhibit
      a wider-beam miss outside the class, and that miss is a
      miss the audit does not claim to cover, not an audit bug.
      NAMED OUTSIDE-CLASS WITNESS (Round 8 -- verification's
      Round 7 sweep, seed 400, 5x5 ring, 6 rules): audit best
      4/6 (gain 2/3) while beam-32 scores 5/6 -- and beam-64
      also scores 5/6, so doubling the width again does not
      close it either. The boundary stays at widths <= 20: NO
      beam width is added for seed 400, because the proved
      limitation above says the next width always has its own
      witness, and chasing widths is the same boundary moved,
      not removed (seed 402 moved it 8 -> 20; seed 400 would
      move it 20 -> 32). A miss outside the class is recorded
      as the NAMED LIMIT of the claim, with the boundary
      stated here and in ``research/radical-engine-design.md``
      §10e, not patched by adding a baseline. See
      ``tests/test_shortcut_audit.py::TestSeed400OutsideClass``.
    - LOOKAHEAD DEPTH: 1 step, top-3 candidates. Deeper
      lookahead is outside the class (R29b, reproduced in the
      engine: lookahead+repair ITSELF misses ([CountEq 3], 3)
      while brute force solves -- the proposed fix is itself
      incomplete).
    - EXHAUSTIVE BUDGET: 3000 complete drawings. Exhaustive
      beyond the budget is outside the class. The NAMED
      boundary witness is the count-12 task (13x1, count # ==
      12 + position (12,0)): the count rule gives NO gradient
      until exactly 12 cells are filled, so every
      no-global-planning baseline caps at 1/2 (the position
      rule only), and the first solving leaf in the exhaustive
      DFS order is the 4096th leaf (0-indexed 4095) -- past the
      budget -- while brute force solves it. The gain there is
      0.5, not 1.0.
    - WHOLE-DRAWING COUNT PLANNING is outside the class BY
      DESIGN: the baselines use no global planning, and a task
      whose solution needs the whole drawing's count planned at
      once (the count-12 witness) is exactly such a task. A
      baseline that planned counts globally would BE a global
      planner, and the audit measures what NO-global-planning
      strategies capture -- so the miss is recorded as the
      boundary of the claim, not patched by adding a planner.
      What the audit DOES guarantee on every task, including
      count-12, is that the gain equals the max over exactly
      the nine named drawings (``test_count12_witness``).
    - R29a/R29c as stated are CLOSED in the engine: R29a's
      lookahead-solves-while-landed-gain-is-0 is closed because
      lookahead+repair IS a landed baseline now (it solves the
      engine port 2/2); R29c's union-audit miss is closed
      because the landed audit's exhaustive baseline -- which
      red's union lacked -- solves the port 2/2. Both ports are
      asserted in ``TestR29Ports`` with the Bool-model miss
      mechanism reproduced on the relevant baselines first.
* SHORTCUT-REMOVED VARIANTS (``relabel_task``): the same task
  with symbols/colours shuffled (same structure, same rules,
  different surface labels) and its ideal relabelled, so
  verification still works. A model that solves the original
  but not the variant relied on surface labels, not structure;
  ``shortcut_removed_drop`` reports that drop.

The audit output IS the checkable premise of the conditional
claim: IF tasks are fresh AND the shortcut gain is bounded,
THEN the joint score carries information about L. This module
measures the gain; it proves nothing about L itself.

This module is pure and deterministic: no I/O, no randomness
except the caller's seed for relabelling, no model calls, no
fabricated data. The greedy baseline reuses the rule checker's
own adjacency geometry (``engine.rules._cells_in_direction``,
``_matches_side``) so the baseline cannot drift from the
checker it is audited against.
"""

from __future__ import annotations

import random
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .blocks import Block, Drawing
from .program import Rule, Task, rule_params
from .rules import (
    _cells_in_direction, _matches_side, check_rules,
)
from .textgen import describe, prompt
from .verify import verify_drawing

__all__ = [
    "GLOBAL_PLANNING_KINDS",
    "LOCAL_KINDS",
    "BASELINE_NAMES",
    "EXHAUSTIVE_NODE_BUDGET",
    "has_global_planning_rule",
    "global_planning_kinds",
    "greedy_local_drawing",
    "local_search_drawing",
    "lookahead_repair_drawing",
    "beam_search_drawing",
    "beam_repair_drawing",
    "exhaustive_search_drawing",
    "baseline_rule_shares",
    "family_audit_gain",
    "template_cells",
    "template_drawing",
    "ShortcutAudit",
    "audit_task",
    "flag_model",
    "relabel_task",
    "shortcut_removed_drop",
]

#: The audit's named strategy class (Round 5 restatement, Round 7
#: widths): the gain bounds shortcut capture by EXACTLY these
#: baseline drawings, no more. See the module docstring and
#: ``research/radical-engine-design.md`` §9.
BASELINE_NAMES: Tuple[str, ...] = (
    "greedy",
    "template",
    "local_search",
    "lookahead",
    "beam8",
    "beam16",
    "beam20",
    "beam_repair",
    "exhaustive",
)

#: Node budget for the exhaustive-search baseline: the maximum
#: number of COMPLETE drawings evaluated. A task whose whole
#: candidate tree fits the budget is searched exhaustively;
#: a larger task is searched only within the budget, and the
#: best drawing found is returned. The budget is the honest
#: limit of that baseline, recorded here.
EXHAUSTIVE_NODE_BUDGET: int = 3000

#: Rule kinds that require GLOBAL planning: their satisfaction
#: cannot be decided from any single cell or local neighbourhood
#: -- they constrain the whole drawing (how many of a colour,
#: what share, an equal split, a repeating period, a mirror, a
#: built shape). No local shortcut can satisfy them.
GLOBAL_PLANNING_KINDS: Tuple[str, ...] = (
    "count", "percentage", "mixed", "equal_division",
    "tiling", "symmetry", "construction",
)

#: Rule kinds a local strategy CAN satisfy cell by cell: a pin
#: on one cell, an empty rectangle, a ban/requirement between
#: neighbours. These are the constraints the greedy baseline is
#: allowed to use.
LOCAL_KINDS: Tuple[str, ...] = (
    "adjacency_ban", "adjacency_require", "position", "exclusion",
)


def has_global_planning_rule(task: Any) -> bool:
    """True iff the task contains at least one global-planning
    rule (see ``GLOBAL_PLANNING_KINDS``). A task without one is
    shortcut-exposed by construction."""
    return any(r.kind in GLOBAL_PLANNING_KINDS for r in task.rules)


def global_planning_kinds(task: Any) -> Tuple[str, ...]:
    """The global-planning rule kinds present on the task,
    sorted, deduplicated."""
    return tuple(sorted({r.kind for r in task.rules
                         if r.kind in GLOBAL_PLANNING_KINDS}))


# ---------------------------------------------------------------------------
# Greedy local baseline: no global planning, local rules only
# ---------------------------------------------------------------------------


def _ban_violated(rule: Rule, candidate: Block,
                  placed: Dict[Tuple[int, int], Block],
                  width: int, height: int) -> bool:
    """True iff placing ``candidate`` would violate an
    ``adjacency_ban`` rule against an already-placed cell.
    Both directions are checked: the candidate as the first
    side against a placed second side, and a placed first side
    against the candidate as the second side (the direction is
    relative to the first-side cell, so the two cases differ
    for left/right rules)."""
    first, second = rule.get("first"), rule.get("second")
    direction = rule.get("direction")
    radius = int(rule.get("radius"))
    for (px, py), pblock in placed.items():
        if _matches_side(first, pblock) \
                and _matches_side(second, candidate):
            if (candidate.x, candidate.y) in _cells_in_direction(
                    width, height, px, py, radius, direction):
                return True
        if _matches_side(first, candidate) \
                and _matches_side(second, pblock):
            if (px, py) in _cells_in_direction(
                    width, height, candidate.x, candidate.y,
                    radius, direction):
                return True
    return False


def greedy_local_drawing(task: Any) -> Drawing:
    """The greedy-local baseline drawing: cells filled in
    row-major order, each cell taking the first value (first
    colour x first symbol, in task order, then empty) that keeps
    every LOCAL rule satisfied on the cells placed so far.
    Global rules are never consulted -- the baseline does not
    know how many of a colour there should be, whether the
    drawing mirrors, or what repeats. ``adjacency_require`` is
    not enforced during construction (it is non-monotone: a
    later neighbour can still satisfy it); it is judged, like
    every rule, by the real checker on the finished drawing.
    A POSITION PIN is placed unconditionally: a pin is a hard
    local constraint, and dropping it for a ban conflict would
    violate the baseline's own contract (Round 4 fix, seed 305:
    the blue-B pin at (4,1) was dropped and the cell left empty).
    If a pin conflicts with a ban, the pin is placed and the BAN
    is the rule that fails, visibly, in the checker.
    Deterministic: fixed cell order, fixed value order."""
    width, height = int(task.width), int(task.height)
    colors = tuple(task.allowed_colors)
    symbols = tuple(task.allowed_symbols)
    rules = list(task.rules)
    position_rules = [r for r in rules if r.kind == "position"]
    exclusion_rules = [r for r in rules if r.kind == "exclusion"]
    ban_rules = [r for r in rules if r.kind == "adjacency_ban"]
    placed: Dict[Tuple[int, int], Block] = {}
    for y in range(height):
        for x in range(width):
            pinned = None
            for r in position_rules:
                if int(r.get("x")) == x and int(r.get("y")) == y:
                    pinned = (r.get("color"), r.get("symbol"))
            excluded = any(
                int(r.get("x0")) <= x <= int(r.get("x1"))
                and int(r.get("y0")) <= y <= int(r.get("y1"))
                for r in exclusion_rules)
            if pinned is not None:
                # A position pin is a HARD local constraint: it is
                # placed UNCONDITIONALLY, never dropped. If it
                # conflicts with an adjacency ban against
                # already-placed cells, the BAN is the rule that
                # fails (the real checker reports it) -- the pin
                # itself is satisfied. Round 4 fix: seed 305
                # dropped the blue-B pin at (4,1) on exactly this
                # conflict, leaving the cell empty while the
                # baseline claimed to satisfy the local rules.
                # (A pin inside an exclusion zone, or two pins
                # disagreeing at one cell, cannot occur on a valid
                # task -- the generator's static feasibility check
                # refuses such rule sets -- so unconditional
                # placement is safe here.)
                placed[(x, y)] = Block(
                    x=x, y=y, color=pinned[0], symbol=pinned[1])
                continue
            if excluded:
                continue
            for value in [(c, s) for c in colors for s in symbols]:
                block = Block(x=x, y=y, color=value[0], symbol=value[1])
                if any(_ban_violated(r, block, placed, width, height)
                       for r in ban_rules):
                    continue
                placed[(x, y)] = block
                break
            # If every value violates a ban, the cell stays empty:
            # empty never violates a ban, and no pin is involved.
    return Drawing.from_cells(
        width, height, list(placed.values()))


# ---------------------------------------------------------------------------
# Local-search baseline: the verification team's own shortcuts, run
# verbatim as a baseline (Round 4 -- refutation 2 fix)
# ---------------------------------------------------------------------------
#
# Round 3 refutation 2: the audit's gain UNDER-MEASURED shortcut
# capture -- local-search shortcuts (repair, beam-4, 1-step
# lookahead) beat the two weak baselines in rules on 3/5 probed
# tasks (302: 8/9 vs 7/9; 307: 7/11 vs 4/11; 311: 6/7 vs 3/7).
# The audit now CONTAINS those strategies as a baseline instead of
# being beaten by them: ``local_search_drawing`` is the best (by
# rules satisfied) of the verification team's S1 (rule-maximising
# greedy fill + single-cell repair passes) and S2 (row-major beam
# search, width 4, by rules satisfied), implemented verbatim --
# same candidate order, same tie-breaking, same pass counts -- so
# by construction the audit's gain is >= either strategy's rules
# on EVERY task, not just the three probed ones.
#
# This baseline READS the rules (it hill-climbs on rules
# satisfied) but plans only locally: one cell at a time, no
# whole-drawing plan, no backtracking beyond single-cell repair.
# It NEVER reads the ideal. It is a shortcut in exactly the sense
# the verification team's strategies are: no global planning, no
# ideal reading. It is deliberately stronger than the greedy-local
# baseline (which never consults global rules at all) and the
# template (which reads no rule at all); the three baselines
# measure three different shortcut strengths, and the gain is the
# best of the three.


def _local_search_candidates(task: Any
                             ) -> List[Optional[Tuple[str, str]]]:
    """Fixed candidate order for local search: empty first, then
    colour x symbol in task order. Ties are broken by this order
    (the first best wins), exactly as in the verification team's
    strategies."""
    out: List[Optional[Tuple[str, str]]] = [None]
    for color in task.allowed_colors:
        for symbol in task.allowed_symbols:
            out.append((color, symbol))
    return out


def _local_search_sat(task: Any, drawing: Drawing) -> int:
    """Rules satisfied by ``drawing`` on ``task`` (-1 on any
    checker error, mirroring the verification probe)."""
    try:
        return sum(1 for r in check_rules(list(task.rules), drawing)
                   if r.satisfied)
    except Exception:
        return -1


def _grid_drawing(task: Any,
                  grid: List[List[Optional[Block]]]) -> Drawing:
    return Drawing(width=int(task.width), height=int(task.height),
                   cells=tuple(tuple(row) for row in grid))


def _rule_maximising_fill(task: Any) -> Drawing:
    """Row-major one-pass fill; at each cell keep the option that
    maximises satisfied rules on the partial drawing so far.
    Never revises an earlier cell. (Verification team's S1
    starting point.)"""
    grid: List[List[Optional[Block]]] = [
        [None for _ in range(int(task.width))]
        for _ in range(int(task.height))]
    cands = _local_search_candidates(task)
    for y in range(int(task.height)):
        for x in range(int(task.width)):
            best: Optional[Tuple[str, str]] = None
            best_sat = -1
            for cand in cands:
                grid[y][x] = (Block(x=x, y=y, color=cand[0],
                                    symbol=cand[1])
                              if cand is not None else None)
                sat = _local_search_sat(task, _grid_drawing(task, grid))
                if sat > best_sat:
                    best, best_sat = cand, sat
            grid[y][x] = (Block(x=x, y=y, color=best[0], symbol=best[1])
                          if best is not None else None)
    return _grid_drawing(task, grid)


def _repair(task: Any, base: Drawing, passes: int = 2) -> Drawing:
    """Single-cell hill-climbing repair of ``base``: up to
    ``passes`` full sweeps over the grid in row-major order; at
    each cell try every candidate value and keep the one that
    maximises rules satisfied on the whole drawing (strict
    improvement only -- ties keep the current value). Stops
    early when a full sweep improves nothing. (Verification
    team's S1: repair of the rule-maximising fill.)"""
    grid: List[List[Optional[Block]]] = [
        [base.cells[y][x] for x in range(int(task.width))]
        for y in range(int(task.height))]
    cands = _local_search_candidates(task)
    for _ in range(passes):
        improved = False
        for y in range(int(task.height)):
            for x in range(int(task.width)):
                cur = grid[y][x]
                best, best_sat = cur, _local_search_sat(
                    task, _grid_drawing(task, grid))
                for cand in cands:
                    grid[y][x] = (Block(x=x, y=y, color=cand[0],
                                        symbol=cand[1])
                                  if cand is not None else None)
                    sat = _local_search_sat(
                        task, _grid_drawing(task, grid))
                    if sat > best_sat:
                        best, best_sat = grid[y][x], sat
                        improved = True
                grid[y][x] = best
        if not improved:
            break
    return _grid_drawing(task, grid)


def _beam_search(task: Any, width: int = 4) -> Drawing:
    """Row-major beam search of the given width by rules
    satisfied: at each cell extend every beam drawing with every
    candidate value, keep the ``width`` best (stable sort, so
    ties keep beam-then-candidate order). (Verification team's
    S2, beam-4.)"""
    cands = _local_search_candidates(task)
    cells = [(x, y) for y in range(int(task.height))
             for x in range(int(task.width))]
    beam: List[List[List[Optional[Block]]]] = [
        [[None for _ in range(int(task.width))]
         for _ in range(int(task.height))]]
    for (x, y) in cells:
        nxt = []
        for grid in beam:
            for cand in cands:
                g2 = [row[:] for row in grid]
                g2[y][x] = (Block(x=x, y=y, color=cand[0], symbol=cand[1])
                            if cand is not None else None)
                nxt.append((g2, _local_search_sat(
                    task, _grid_drawing(task, g2))))
        nxt.sort(key=lambda gs: -gs[1])
        beam = [g for g, _ in nxt[:width]]
    return _grid_drawing(task, beam[0])


def local_search_drawing(task: Any) -> Drawing:
    """The local-search baseline drawing: the better (by rules
    satisfied) of the verification team's two local-search
    strategies -- S1 (rule-maximising greedy fill + repair) and
    S2 (beam-4). Ties go to S1. Deterministic: fixed candidate
    order, fixed cell order, stable beam sort. Reads the rules,
    never the ideal; plans one cell at a time, never globally."""
    repaired = _repair(task, _rule_maximising_fill(task))
    beamed = _beam_search(task, width=4)
    if _local_search_sat(task, beamed) > _local_search_sat(task, repaired):
        return beamed
    return repaired


# ---------------------------------------------------------------------------
# Lookahead+repair, beam-8, beam-4+repair, exhaustive (Round 5)
# ---------------------------------------------------------------------------
#
# Round 4 refutation 2 (fresh task): the strengthened audit STILL
# under-measured -- seed 317, lookahead+repair scored 17/19 raw
# vs the audit's best 16/19. Round 4 refutation 3 (red R26b/c):
# the landed audit misses W4 in the Bool model while beam-8
# solves it. The audit now contains those strategies as
# baselines instead of being beaten by them, exactly as Round 4
# absorbed S1/S2. Each is implemented with the verification
# team's / red's semantics, verbatim where they were given:
# lookahead is the probe's S3 (top-3 by immediate sat, 1-step
# lookahead on the next cell); beam-8 is the same beam search
# as S2 with width 8; beam-4+repair is the probe's X3 (S2
# drawing repaired); exhaustive is a width-free depth-first
# search over complete drawings within a node budget.
#
# HONEST LIMIT, MEASURED: on the verification team's W4 engine
# port (exclusion on (1,0) + count # == 4, 5x1) the engine's
# beam-8 SOLVES (2/2) while beam-4 scores 1/2 -- R26c transfers
# to the engine on that port. But the greedy baseline ALSO
# solves that port (2/2: it fills the unexcluded cells with the
# first value, completing the count), so the Bool-model miss
# does not transfer to the engine as a rules-share miss in the
# first place; the exhaustive baseline provides the
# independent, greedy-free closure (it solves W4 in 24 leaves).
# See tests/test_shortcut_audit.py::TestW4Port for the measured
# numbers per baseline.


def _lookahead(task: Any) -> Drawing:
    """1-step-lookahead fill (verification team's S3): row-major;
    at each cell score every candidate by rules satisfied on the
    partial drawing, take the top 3, and keep the one whose best
    next-cell continuation scores highest (key: (next-best,
    immediate-best)); the last cell has no next cell, so its key
    is (immediate-best, immediate-best). Ties keep the first
    candidate in the top-3 order. Reads the rules, never the
    ideal; plans one cell plus one lookahead cell at a time."""
    grid: List[List[Optional[Block]]] = [
        [None for _ in range(int(task.width))]
        for _ in range(int(task.height))]
    cands = _local_search_candidates(task)
    cells = [(x, y) for y in range(int(task.height))
             for x in range(int(task.width))]
    for idx, (x, y) in enumerate(cells):
        scored = []
        for cand in cands:
            grid[y][x] = (Block(x=x, y=y, color=cand[0], symbol=cand[1])
                          if cand is not None else None)
            scored.append((_local_search_sat(task, _grid_drawing(task, grid)),
                           cand))
        scored.sort(key=lambda t: -t[0])
        best: Optional[Tuple[str, str]] = None
        best_key = None
        for _, cand in scored[:3]:
            grid[y][x] = (Block(x=x, y=y, color=cand[0], symbol=cand[1])
                          if cand is not None else None)
            if idx + 1 < len(cells):
                nx, ny = cells[idx + 1]
                next_best = -1
                for cand2 in cands:
                    grid[ny][nx] = (Block(x=nx, y=ny, color=cand2[0],
                                           symbol=cand2[1])
                                    if cand2 is not None else None)
                    next_best = max(
                        next_best,
                        _local_search_sat(task, _grid_drawing(task, grid)))
                grid[ny][nx] = None
                key = (next_best, scored[0][0])
            else:
                key = (scored[0][0], scored[0][0])
            if best_key is None or key > best_key:
                best, best_key = cand, key
        grid[y][x] = (Block(x=x, y=y, color=best[0], symbol=best[1])
                      if best is not None else None)
    return _grid_drawing(task, grid)


def lookahead_repair_drawing(task: Any) -> Drawing:
    """The lookahead+repair baseline drawing: the 1-step-lookahead
    fill (``_lookahead``) repaired by single-cell repair passes
    (``_repair``). Deterministic: fixed candidate order, fixed
    cell order. Reads the rules, never the ideal."""
    return _repair(task, _lookahead(task))


def beam_search_drawing(task: Any, width: int = 8) -> Drawing:
    """The beam-search baseline drawing at the given width
    (default 8): row-major beam search by rules satisfied, the
    same search as S2 (``_beam_search``) with the width as the
    only parameter. Deterministic: fixed candidate order, fixed
    cell order, stable beam sort. Reads the rules, never the
    ideal."""
    return _beam_search(task, width=width)


def beam_repair_drawing(task: Any, width: int = 4) -> Drawing:
    """The beam+repair baseline drawing: the beam search drawing
    at the given width (default 4, the verification team's X3)
    repaired by single-cell repair passes. Deterministic.
    Reads the rules, never the ideal."""
    return _repair(task, _beam_search(task, width=width))


def _exhaustive_search(task: Any,
                       node_budget: int = EXHAUSTIVE_NODE_BUDGET
                       ) -> Drawing:
    """Width-free depth-first search over COMPLETE drawings in
    fixed candidate order (empty first, then colour x symbol in
    task order), row-major. Only complete drawings are scored
    (one node = one complete drawing evaluated); the best by
    rules satisfied is kept (ties keep the first found). Stops
    early on a drawing satisfying every rule, or when
    ``node_budget`` complete drawings have been evaluated --
    the budget is the honest limit: a task whose whole
    candidate tree fits the budget is searched exhaustively
    (W4: 2^5 = 32 leaves, 24 evaluated before the solution is
    found); a larger task is searched only within the budget
    and the best drawing found is returned. Deterministic.
    Reads the rules, never the ideal."""
    cells = [(x, y) for y in range(int(task.height))
             for x in range(int(task.width))]
    cands = _local_search_candidates(task)
    total = len(task.rules)
    grid: List[List[Optional[Block]]] = [
        [None for _ in range(int(task.width))]
        for _ in range(int(task.height))]
    best = _grid_drawing(task, grid)
    best_sat = _local_search_sat(task, best)
    nodes = [0]

    def _dfs(i: int) -> None:
        nonlocal best, best_sat
        if best_sat >= total or nodes[0] >= node_budget:
            return
        if i == len(cells):
            nodes[0] += 1
            sat = _local_search_sat(task, _grid_drawing(task, grid))
            if sat > best_sat:
                best_sat = sat
                best = _grid_drawing(task, grid)
            return
        x, y = cells[i]
        for cand in cands:
            if best_sat >= total or nodes[0] >= node_budget:
                return
            grid[y][x] = (Block(x=x, y=y, color=cand[0], symbol=cand[1])
                          if cand is not None else None)
            _dfs(i + 1)
        grid[y][x] = None

    _dfs(0)
    return best


def exhaustive_search_drawing(
        task: Any,
        node_budget: int = EXHAUSTIVE_NODE_BUDGET) -> Drawing:
    """The exhaustive-search baseline drawing: the best complete
    drawing found by width-free depth-first search within
    ``node_budget`` complete drawings (default
    ``EXHAUSTIVE_NODE_BUDGET``). Deterministic. Reads the rules,
    never the ideal; on small tasks it is a complete search."""
    return _exhaustive_search(task, node_budget=node_budget)


# ---------------------------------------------------------------------------
# Memorized-pattern baseline: the shape family, rules unread
# ---------------------------------------------------------------------------


def template_cells(shape_kind: str, width: int, height: int
                   ) -> set:
    """The memorized template for a shape family: the cells of
    the most common shape of that family, centred on the grid.
    The baseline does not read the task's rules -- it draws the
    family shape it has memorized. Irregular shapes have no
    memorized template; the fallback is the generic centred
    cross, the most common memorized shape there is."""
    cx, cy = width // 2, height // 2
    if shape_kind == "rectangle_solid":
        return {(x, y) for y in range(height) for x in range(width)}
    if shape_kind in ("rectangle_hollow", "ring"):
        return {(x, y) for y in range(height) for x in range(width)
                if x in (0, width - 1) or y in (0, height - 1)}
    if shape_kind == "pyramid":
        cells = set()
        for r in range(height):
            for x in range(max(0, cx - r), min(width, cx + r + 1)):
                cells.add((x, r))
        return cells
    if shape_kind in ("cross", "irregular"):
        return ({(x, cy) for x in range(width)}
                | {(cx, y) for y in range(height)})
    if shape_kind == "line":
        return {(x, cy) for x in range(width)}
    if shape_kind == "l_shape":
        return ({(0, y) for y in range(height)}
                | {(x, height - 1) for x in range(width)})
    if shape_kind == "checker":
        return {(x, y) for y in range(height) for x in range(width)
                if (x + y) % 2 == 0}
    if shape_kind == "diagonal":
        return {(i, i) for i in range(min(width, height))}
    raise ValueError(f"unknown shape kind {shape_kind!r}")


def template_drawing(task: Any) -> Drawing:
    """The memorized-template baseline drawing: the family
    template of ``task.shape_kind`` drawn in the task's first
    colour and first symbol. No rule is read: the template does
    not know the counts, the pinned cells, or the excluded
    rectangles."""
    color = task.allowed_colors[0]
    symbol = task.allowed_symbols[0]
    cells = template_cells(task.shape_kind, int(task.width),
                           int(task.height))
    return Drawing.from_cells(
        int(task.width), int(task.height),
        [Block(x=x, y=y, color=color, symbol=symbol)
         for (x, y) in sorted(cells)])


# ---------------------------------------------------------------------------
# The audit record
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ShortcutAudit:
    """The shortcut audit for one task: what the nine baselines
    obtain WITHOUT global planning or ideal reading.

    ``shortcut_gain`` is the best baseline's share of the rules
    (rules satisfied / rules total): how much of the task's
    rule set a shortcut can capture. ``shortcut_solves`` is
    True when any baseline's verdict is 1.0 -- the task itself
    is shortcut-solvable, and any model's solve on it is
    indistinguishable from the shortcut. The gain bounds
    capture by exactly the named strategy class (see
    ``BASELINE_NAMES`` and the module docstring): greedy,
    template, local-search, lookahead+repair, beam-8, beam-16,
    beam-20, beam-4+repair, exhaustive-with-budget. It is a lower bound
    on shortcut capture, never a complete bound.
    """

    task_id: str
    has_global_rule: bool
    global_kinds: Tuple[str, ...]
    greedy_verdict: float
    greedy_rules_satisfied: int
    greedy_cells_matching: int
    template_verdict: float
    template_rules_satisfied: int
    template_cells_matching: int
    local_search_verdict: float
    local_search_rules_satisfied: int
    local_search_cells_matching: int
    lookahead_verdict: float
    lookahead_rules_satisfied: int
    lookahead_cells_matching: int
    beam8_verdict: float
    beam8_rules_satisfied: int
    beam8_cells_matching: int
    beam16_verdict: float
    beam16_rules_satisfied: int
    beam16_cells_matching: int
    beam20_verdict: float
    beam20_rules_satisfied: int
    beam20_cells_matching: int
    beam_repair_verdict: float
    beam_repair_rules_satisfied: int
    beam_repair_cells_matching: int
    exhaustive_verdict: float
    exhaustive_rules_satisfied: int
    exhaustive_cells_matching: int
    rules_total: int
    shortcut_gain: float
    shortcut_solves: bool

    def to_dict(self) -> Dict[str, Any]:
        return {
            "task_id": self.task_id,
            "has_global_rule": self.has_global_rule,
            "global_kinds": list(self.global_kinds),
            "greedy_verdict": self.greedy_verdict,
            "greedy_rules_satisfied": self.greedy_rules_satisfied,
            "greedy_cells_matching": self.greedy_cells_matching,
            "template_verdict": self.template_verdict,
            "template_rules_satisfied": self.template_rules_satisfied,
            "template_cells_matching": self.template_cells_matching,
            "local_search_verdict": self.local_search_verdict,
            "local_search_rules_satisfied":
                self.local_search_rules_satisfied,
            "local_search_cells_matching":
                self.local_search_cells_matching,
            "lookahead_verdict": self.lookahead_verdict,
            "lookahead_rules_satisfied":
                self.lookahead_rules_satisfied,
            "lookahead_cells_matching":
                self.lookahead_cells_matching,
            "beam8_verdict": self.beam8_verdict,
            "beam8_rules_satisfied": self.beam8_rules_satisfied,
            "beam8_cells_matching": self.beam8_cells_matching,
            "beam16_verdict": self.beam16_verdict,
            "beam16_rules_satisfied": self.beam16_rules_satisfied,
            "beam16_cells_matching": self.beam16_cells_matching,
            "beam20_verdict": self.beam20_verdict,
            "beam20_rules_satisfied": self.beam20_rules_satisfied,
            "beam20_cells_matching": self.beam20_cells_matching,
            "beam_repair_verdict": self.beam_repair_verdict,
            "beam_repair_rules_satisfied":
                self.beam_repair_rules_satisfied,
            "beam_repair_cells_matching":
                self.beam_repair_cells_matching,
            "exhaustive_verdict": self.exhaustive_verdict,
            "exhaustive_rules_satisfied":
                self.exhaustive_rules_satisfied,
            "exhaustive_cells_matching":
                self.exhaustive_cells_matching,
            "rules_total": self.rules_total,
            "shortcut_gain": self.shortcut_gain,
            "shortcut_solves": self.shortcut_solves,
        }


# ---------------------------------------------------------------------------
# THE gain aggregation (Round 6 -- single definition, see the
# module docstring). Per-task gain = max over the nine baselines
# of the rules share; family gain = SUM over tasks of per-task
# gains. ``_baseline_verdicts`` runs the nine baselines once;
# ``audit_task`` and ``baseline_rule_shares`` both read from it,
# so the per-task gain cannot drift between the two.
# ---------------------------------------------------------------------------


def _baseline_verdicts(task: Any) -> Dict[str, Any]:
    """The nine baseline drawings, each scored by the ONE
    verifier. Keys are ``BASELINE_NAMES``. This is the single
    place the baselines are run for the gain; ``audit_task``
    (the record) and ``baseline_rule_shares`` (the shares) both
    read these results."""
    return {
        "greedy": verify_drawing(task, greedy_local_drawing(task)),
        "template": verify_drawing(task, template_drawing(task)),
        "local_search": verify_drawing(
            task, local_search_drawing(task)),
        "lookahead": verify_drawing(
            task, lookahead_repair_drawing(task)),
        "beam8": verify_drawing(
            task, beam_search_drawing(task, width=8)),
        "beam16": verify_drawing(
            task, beam_search_drawing(task, width=16)),
        "beam20": verify_drawing(
            task, beam_search_drawing(task, width=20)),
        "beam_repair": verify_drawing(
            task, beam_repair_drawing(task, width=4)),
        "exhaustive": verify_drawing(
            task, exhaustive_search_drawing(task)),
    }


def baseline_rule_shares(task: Any) -> Dict[str, float]:
    """The per-baseline rules share on ``task``: for each of the
    nine baselines, rules satisfied / rules total, in [0,1]
    (0.0 when the task has no rules). The per-task gain is the
    MAX of these shares (``audit_task``); the family gain is the
    SUM of the per-task gains (``family_audit_gain``)."""
    rules_total = len(task.rules)
    verdicts = _baseline_verdicts(task)
    if not rules_total:
        return {name: 0.0 for name in BASELINE_NAMES}
    return {name: verdicts[name].rules_satisfied / rules_total
            for name in BASELINE_NAMES}


def family_audit_gain(tasks: Any) -> float:
    """THE family gain aggregation (Round 6, single definition
    for the whole project; Round 7 boundary + loosening stated
    in the module docstring): the SUM over tasks of the per-task
    gains, each per-task gain being the max over the nine
    baselines of the rules share in [0,1]. This is the threshold
    g for premise X (``engine/held_out.py`` calls this; it
    computes no aggregation of its own). Max-of-sums -- the best
    baseline's total over the family -- is NOT this function and
    is used nowhere in the engine: on the witness gains
    (1,0)/(0,1) it gives 1 where this function gives 2, and the
    two thresholds decide premise X differently there (see
    ``tests/test_shortcut_audit.py::TestGainAggregation``).
    The two aggregations agree IFF one baseline dominates
    pointwise (``red6_fix_boundary``); otherwise sum-of-maxes
    credits strictly more than any single baseline achieves,
    and the excess grows without bound with the family
    (``red6_fix_loosens_unbounded``) -- see the module
    docstring and ``tests/test_shortcut_audit.py::
    TestR31Loosening``."""
    return float(sum(max(baseline_rule_shares(t).values())
                     for t in tasks))


def audit_task(task: Any) -> ShortcutAudit:
    """Run all nine shortcut baselines on ``task`` and report what
    they obtain. The model's score on this task is reported WITH
    this audit (see :func:`flag_model`): a score the baselines
    already reach is not evidence of general intelligence.
    ``shortcut_gain`` is the max over the nine baselines of the
    rules share -- the per-task gain of the single aggregation
    definition (see the module docstring); the family gain
    (``family_audit_gain``) sums these per-task gains."""
    verdicts = _baseline_verdicts(task)
    greedy = verdicts["greedy"]
    template = verdicts["template"]
    local_search = verdicts["local_search"]
    lookahead = verdicts["lookahead"]
    beam8 = verdicts["beam8"]
    beam16 = verdicts["beam16"]
    beam20 = verdicts["beam20"]
    beam_repair = verdicts["beam_repair"]
    exhaustive = verdicts["exhaustive"]
    rules_total = len(task.rules)
    best_rules = max(greedy.rules_satisfied,
                     template.rules_satisfied,
                     local_search.rules_satisfied,
                     lookahead.rules_satisfied,
                     beam8.rules_satisfied,
                     beam16.rules_satisfied,
                     beam20.rules_satisfied,
                     beam_repair.rules_satisfied,
                     exhaustive.rules_satisfied)
    gain = (best_rules / rules_total) if rules_total else 0.0
    return ShortcutAudit(
        task_id=str(task.task_id),
        has_global_rule=has_global_planning_rule(task),
        global_kinds=global_planning_kinds(task),
        greedy_verdict=greedy.verdict,
        greedy_rules_satisfied=greedy.rules_satisfied,
        greedy_cells_matching=greedy.cells_matching,
        template_verdict=template.verdict,
        template_rules_satisfied=template.rules_satisfied,
        template_cells_matching=template.cells_matching,
        local_search_verdict=local_search.verdict,
        local_search_rules_satisfied=local_search.rules_satisfied,
        local_search_cells_matching=local_search.cells_matching,
        lookahead_verdict=lookahead.verdict,
        lookahead_rules_satisfied=lookahead.rules_satisfied,
        lookahead_cells_matching=lookahead.cells_matching,
        beam8_verdict=beam8.verdict,
        beam8_rules_satisfied=beam8.rules_satisfied,
        beam8_cells_matching=beam8.cells_matching,
        beam16_verdict=beam16.verdict,
        beam16_rules_satisfied=beam16.rules_satisfied,
        beam16_cells_matching=beam16.cells_matching,
        beam20_verdict=beam20.verdict,
        beam20_rules_satisfied=beam20.rules_satisfied,
        beam20_cells_matching=beam20.cells_matching,
        beam_repair_verdict=beam_repair.verdict,
        beam_repair_rules_satisfied=beam_repair.rules_satisfied,
        beam_repair_cells_matching=beam_repair.cells_matching,
        exhaustive_verdict=exhaustive.verdict,
        exhaustive_rules_satisfied=exhaustive.rules_satisfied,
        exhaustive_cells_matching=exhaustive.cells_matching,
        rules_total=rules_total,
        shortcut_gain=gain,
        shortcut_solves=(greedy.verdict == 1.0
                         or template.verdict == 1.0
                         or local_search.verdict == 1.0
                         or lookahead.verdict == 1.0
                         or beam8.verdict == 1.0
                         or beam16.verdict == 1.0
                         or beam20.verdict == 1.0
                         or beam_repair.verdict == 1.0
                         or exhaustive.verdict == 1.0),
    )


def flag_model(result: Any, audit: ShortcutAudit) -> bool:
    """True iff a model's result is AT the shortcut level: its
    verdict is no better than the best baseline's verdict AND
    its rules satisfied are no better than the best baseline's
    (best over all nine baselines: greedy / template /
    local-search / lookahead+repair / beam-8 / beam-16 /
    beam-20 / beam-4+repair / exhaustive). Such a score is flagged, not celebrated --
    the model did no better than a strategy with no global
    planning and no ideal reading. A solve (verdict 1.0) is
    never flagged unless a baseline also solves (in which case
    the task itself is shortcut-solvable)."""
    best_verdict = max(audit.greedy_verdict, audit.template_verdict,
                       audit.local_search_verdict,
                       audit.lookahead_verdict, audit.beam8_verdict,
                       audit.beam16_verdict, audit.beam20_verdict,
                       audit.beam_repair_verdict,
                       audit.exhaustive_verdict)
    best_rules = max(audit.greedy_rules_satisfied,
                     audit.template_rules_satisfied,
                     audit.local_search_rules_satisfied,
                     audit.lookahead_rules_satisfied,
                     audit.beam8_rules_satisfied,
                     audit.beam16_rules_satisfied,
                     audit.beam20_rules_satisfied,
                     audit.beam_repair_rules_satisfied,
                     audit.exhaustive_rules_satisfied)
    return (float(result.verdict) <= best_verdict
            and int(result.rules_satisfied) <= best_rules)


# ---------------------------------------------------------------------------
# Shortcut-removed variant: same structure, shuffled surface labels
# ---------------------------------------------------------------------------


def _deranged_perm(rng: random.Random,
                   items: Sequence[str]) -> Tuple[str, ...]:
    """A permutation of ``items`` that moves at least one label
    (when there are two or more): a shuffle that comes out
    identity has its first two entries swapped. With fewer than
    two labels there is nothing to shuffle."""
    items = list(items)
    if len(items) < 2:
        return tuple(items)
    perm = items[:]
    rng.shuffle(perm)
    if perm == items:
        perm[0], perm[1] = perm[1], perm[0]
    return tuple(perm)


def _map_rule(rule: Rule, color_map: Dict[str, str],
              symbol_map: Dict[str, str]) -> Rule:
    """The same rule with its colour/symbol labels relabelled.
    Rules without labels (symmetry, tiling, exclusion,
    construction) are unchanged. A value outside the task
    alphabets is left unchanged rather than refused."""
    params = dict(rule.params)
    kind = rule.kind
    if kind in ("count", "percentage"):
        target = params.get("target")
        if target == "color":
            params["value"] = color_map.get(params["value"],
                                            params["value"])
        elif target == "symbol":
            params["value"] = symbol_map.get(params["value"],
                                             params["value"])
    elif kind == "mixed":
        target = params.get("target")
        mapping = color_map if target == "color" else \
            symbol_map if target == "symbol" else {}
        for key in ("value1", "value2"):
            params[key] = mapping.get(params[key], params[key])
    elif kind == "equal_division":
        target = params.get("target")
        mapping = color_map if target == "color" else \
            symbol_map if target == "symbol" else {}
        params["values"] = ",".join(
            mapping.get(v, v) for v in params["values"].split(","))
    elif kind in ("adjacency_ban", "adjacency_require"):
        for key in ("first", "second"):
            side_kind, _, side_val = params[key].partition(":")
            if side_kind == "color":
                params[key] = "color:" + color_map.get(
                    side_val, side_val)
            elif side_kind == "symbol":
                params[key] = "symbol:" + symbol_map.get(
                    side_val, side_val)
    elif kind == "position":
        params["color"] = color_map.get(params["color"],
                                        params["color"])
        params["symbol"] = symbol_map.get(params["symbol"],
                                          params["symbol"])
    return Rule(kind, rule_params(kind, **params))


def relabel_task(task: Any, seed: int = 0) -> Task:
    """The shortcut-removed variant of ``task``: the same task
    with its symbol and colour labels shuffled (a deterministic
    derangement from ``seed``), the same rules with relabelled
    values, and the ideal drawing relabelled cell for cell -- so
    the variant's ideal still verifies 1.0 on the variant, and
    the structure (positions, rule kinds, grid, uniqueness) is
    unchanged. Only the surface changes: a model that memorized
    the original's labels cannot carry its answer over, while a
    model that read the structure can. The variant's description
    and prompt are regenerated, so every rule sentence is
    restated with the new labels. (Rule ORDER is canonicalized
    by the Task model, so the variant restates the rules through
    their labels, not their order.)"""
    rng = random.Random(seed)
    new_symbols = _deranged_perm(rng, tuple(task.allowed_symbols))
    new_colors = _deranged_perm(rng, tuple(task.allowed_colors))
    symbol_map = dict(zip(task.allowed_symbols, new_symbols))
    color_map = dict(zip(task.allowed_colors, new_colors))
    new_ideal = Drawing.from_cells(
        int(task.width), int(task.height),
        [Block(x=b.x, y=b.y,
               color=color_map.get(b.color, b.color),
               symbol=symbol_map.get(b.symbol, b.symbol))
         for b in task.ideal.filled_cells()])
    new_rules = tuple(
        _map_rule(r, color_map, symbol_map) for r in task.rules)
    variant = Task(
        task_id=str(task.task_id) + f"-R{seed}",
        seed=int(task.seed),
        width=int(task.width), height=int(task.height),
        shape_kind=task.shape_kind, symbol_mode=task.symbol_mode,
        allowed_symbols=new_symbols, allowed_colors=new_colors,
        rules=new_rules, ideal=new_ideal,
        unique=bool(task.unique),
        uniqueness_method=str(task.uniqueness_method),
        uniqueness_detail=str(task.uniqueness_detail),
        position_rule_fraction=float(task.position_rule_fraction),
        global_only_unique=bool(task.global_only_unique),
    )
    variant.description = describe(variant)
    variant.prompt = prompt(variant)
    return variant


def shortcut_removed_drop(original_result: Any,
                          variant_result: Any) -> float:
    """The shortcut-removed drop: the model's verdict on the
    original task minus its verdict on the relabelled variant.
    Positive means the model solved the original but not the
    variant -- it relied on surface labels, not structure.
    Zero means it behaved the same on both. (Negative would
    mean it solved the variant but not the original: noise or
    a variant that is accidentally easier.)"""
    return float(original_result.verdict) - float(variant_result.verdict)
