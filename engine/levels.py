"""Level-adaptive measurement: difficulty ladder + per-model level.

A mean score hides the ceiling: a weak model floored at 0 on
everything and a strong model ceilinged at 1.0 on everything
look the same in a mean -- 0.0 and 1.0 tell you nothing about
HOW FAR each one gets. This module makes the LEVEL a first-class
result: tasks scale in difficulty (grid size, rule count, rule
interaction, irregularity) and each model is reported at the
difficulty where it stops solving.

* The LADDER is ordered task bands. A task's band is set by its
  grid size (``difficulty_band``): planning horizon -- how many
  cells must be placed consistently -- is the primary difficulty
  axis, and it is the only axis that is monotone in the cost of
  solving a task. Rule count, rule interaction and irregularity
  scale WITH the band in the ladder the generator builds
  (``ladder_tasks`` asks for more rules on larger grids), and are
  reported per band; they are not folded into the band number,
  because any rule-count threshold would be arbitrary and would
  mis-band the dense small tasks the uniqueness loop produces.
* The LEVEL (``level_report``) is the highest band in which the
  model solved at least one task, plus solves-per-band. A model
  that solves nothing has level None -- it has no measured
  ceiling yet, which is itself informative (the ladder must go
  lower, not the score must go up).

This module is pure and deterministic given its inputs: no I/O,
no randomness of its own (ladder seeds are derived from the
caller's seed), no model calls, no fabricated data. It imports
only ``engine.drawing`` (for the ladder generator) and reads
``WriteResult.verdict`` -- the binary verdict -- for solves.
"""

from __future__ import annotations

import random
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .drawing import generate_task

__all__ = [
    "BAND_MAX_CELLS",
    "BAND_SPECS",
    "difficulty_band",
    "BandResult",
    "LevelReport",
    "level_from_bands",
    "level_report",
    "ladder_tasks",
]

#: Ordered ladder, by grid size: band ``b`` holds tasks with at
#: most ``BAND_MAX_CELLS[b]`` cells. Band 5 is open-ended (any
#: grid larger than 7x7). Thresholds are the square grids
#: 3x3..7x7 -- the sizes the generator and the uniqueness check
#: are built around.
BAND_MAX_CELLS: Tuple[int, ...] = (9, 16, 25, 36, 49)

#: What the ladder ASKS for at each band: (width, height,
#: n_rules). Grid size and rule count scale together, so a
#: higher band means a longer planning horizon AND more
#: interacting constraints. ``n_rules`` is the requested base;
#: the uniqueness loop may add discriminating rules on top.
#: Irregularity scales through the shape family, which the
#: caller picks per band (the default draws it at random, and
#: ``irregular`` appears among the families).
BAND_SPECS: Tuple[Tuple[int, int, int], ...] = (
    (3, 3, 2),
    (4, 4, 4),
    (5, 5, 6),
    (6, 6, 8),
    (7, 7, 10),
    (8, 8, 12),
)


def difficulty_band(task: Any) -> int:
    """The ladder band of ``task`` (duck-typed: needs ``width``
    and ``height``): 0 for grids up to 3x3, 1 up to 4x4, 2 up
    to 5x5, 3 up to 6x6, 4 up to 7x7, 5 for anything larger."""
    cells = int(task.width) * int(task.height)
    for band, cap in enumerate(BAND_MAX_CELLS):
        if cells <= cap:
            return band
    return len(BAND_MAX_CELLS)


@dataclass(frozen=True)
class BandResult:
    """One band of a level report: ``solved`` tasks out of
    ``attempted`` in band ``band``."""

    band: int
    solved: int
    attempted: int


@dataclass(frozen=True)
class LevelReport:
    """A model's level over a task set.

    ``level`` is the highest band in which the model solved at
    least one task (binary verdict 1.0), or None when it solved
    nothing -- no measured ceiling yet. ``bands`` lists every
    attempted band in order with its solves. ``solves`` /
    ``attempted`` are the totals. The report assumes one task
    set; levels from different task sets are not comparable.
    """

    model: str
    level: Optional[int]
    bands: Tuple[BandResult, ...]
    solves: int
    attempted: int


def level_from_bands(model: str,
                     pairs: Sequence[Tuple[int, float]]) -> LevelReport:
    """Aggregate a level report from (band, verdict) pairs
    (verdict 1.0 = solved, 0.0 = not). The aggregation behind
    :func:`level_report`, kept separate so the counting is
    testable without tasks."""
    per_band: Dict[int, List[int]] = {}
    for band, verdict in pairs:
        solved, attempted = per_band.get(band, [0, 0])
        per_band[band] = [solved + (1 if verdict == 1.0 else 0),
                          attempted + 1]
    bands = tuple(
        BandResult(band=b, solved=v[0], attempted=v[1])
        for b, v in sorted(per_band.items())
    )
    solved_bands = [b.band for b in bands if b.solved > 0]
    return LevelReport(
        model=model,
        level=max(solved_bands) if solved_bands else None,
        bands=bands,
        solves=sum(b.solved for b in bands),
        attempted=sum(b.attempted for b in bands),
    )


def level_report(model: str,
                 entries: Sequence[Tuple[Any, Any]]) -> LevelReport:
    """A model's level over ``entries``: (task, WriteResult)
    pairs. The band comes from the task (see
    :func:`difficulty_band`); a solve is a binary verdict of
    1.0. See :class:`LevelReport` for what ``level`` means."""
    pairs = [(difficulty_band(task), float(result.verdict))
             for task, result in entries]
    return level_from_bands(model, pairs)


def ladder_tasks(seed: Optional[int] = None, n_bands: int = 3,
                 **kwargs: Any) -> List[Any]:
    """Generate one fresh task per ladder band, bands
    0..``n_bands``-1, from ``BAND_SPECS`` (larger grids, more
    rules per band). Per-band seeds are derived from ``seed``
    (``None`` = fresh random seeds), so the same seed
    reproduces the same ladder. Extra keyword arguments pass
    through to :func:`engine.drawing.generate_task` (e.g.
    ``shape_kind`` or ``unique_loop=False`` to skip the
    uniqueness loop on the higher bands, which are slow to
    prove)."""
    rng = random.Random(seed)
    tasks = []
    for band in range(min(int(n_bands), len(BAND_SPECS))):
        width, height, n_rules = BAND_SPECS[band]
        tasks.append(generate_task(
            seed=rng.randrange(2 ** 31),
            width=width, height=height, n_rules=n_rules, **kwargs))
    return tasks
