"""Tests for engine.levels: difficulty ladder + per-model level."""

import unittest
from types import SimpleNamespace

from engine.blocks import Block, Drawing
from engine.drawing import generate_task
from engine.levels import (
    BAND_MAX_CELLS, difficulty_band, ladder_tasks, level_from_bands,
    level_report,
)
from engine.verify import verify_drawing
from tests.factories import (
    ALPHABET, COLORS, task_3x3_cross, task_5x5_cross_mercury,
)


def task_4x4():
    """A hand-built 4x4 task (band 1) from engine constructors."""
    ideal = Drawing.from_cells(4, 4, [
        Block(1, 1, "red", "#"), Block(2, 1, "red", "#"),
        Block(1, 2, "blue", "+"), Block(2, 2, "blue", "+"),
    ])
    from engine.program import Rule, Task, rule_params
    rules = (
        Rule("count", rule_params(
            "count", target="color", value="red", n="2", op="==")),
        Rule("count", rule_params(
            "count", target="color", value="blue", n="2", op="==")),
    )
    return Task(
        task_id="T-TEST-4X4", seed=0, width=4, height=4,
        shape_kind="rectangle_solid", symbol_mode="constrained",
        allowed_symbols=ALPHABET, allowed_colors=COLORS,
        rules=rules, ideal=ideal, description="", prompt="")


class TestDifficultyBand(unittest.TestCase):
    def test_fixture_bands(self):
        self.assertEqual(difficulty_band(task_3x3_cross()), 0)
        self.assertEqual(difficulty_band(task_4x4()), 1)
        self.assertEqual(difficulty_band(task_5x5_cross_mercury()), 2)

    def test_band_boundaries(self):
        # (cells, expected band) at every threshold edge.
        for cells, band in [
                (9, 0), (10, 1), (16, 1), (17, 2), (25, 2),
                (26, 3), (36, 3), (37, 4), (49, 4), (50, 5),
                (64, 5)]:
            task = SimpleNamespace(width=cells, height=1)
            self.assertEqual(difficulty_band(task), band, cells)
        self.assertEqual(len(BAND_MAX_CELLS), 5)


class TestLevelFromBands(unittest.TestCase):
    def test_level_is_highest_solved_band(self):
        report = level_from_bands("m", [
            (0, 1.0), (0, 0.0), (1, 1.0), (2, 0.0)])
        self.assertEqual(report.level, 1)
        self.assertEqual(report.solves, 2)
        self.assertEqual(report.attempted, 4)
        self.assertEqual(
            [(b.band, b.solved, b.attempted) for b in report.bands],
            [(0, 1, 2), (1, 1, 1), (2, 0, 1)])

    def test_no_solve_means_no_level(self):
        report = level_from_bands("m", [(0, 0.0), (1, 0.0)])
        self.assertIsNone(report.level)
        self.assertEqual(report.solves, 0)

    def test_non_monotone_level_is_highest_solved_band(self):
        # Round 4 confirmation (recorded in
        # research/radical-engine-design.md §8): performance is
        # NOT monotone in difficulty, so the level is the HIGHEST
        # band with >= 1 solve -- a model that solves ONLY band 3
        # (failing bands 0, 1, 2) reports level 3, not None and
        # not the first failed band. "The difficulty at which it
        # stops solving" is read as the highest difficulty it
        # reaches, because the fixed-sweep ladder already concedes
        # solves are non-monotone.
        report = level_from_bands("m", [
            (0, 0.0), (1, 0.0), (2, 0.0), (3, 1.0)])
        self.assertEqual(report.level, 3)
        self.assertEqual(report.solves, 1)
        self.assertEqual(report.attempted, 4)
        self.assertEqual(
            [(b.band, b.solved, b.attempted) for b in report.bands],
            [(0, 0, 1), (1, 0, 1), (2, 0, 1), (3, 1, 1)])

    def test_empty_means_no_level(self):
        report = level_from_bands("m", [])
        self.assertIsNone(report.level)
        self.assertEqual(report.attempted, 0)


class TestLevelReport(unittest.TestCase):
    def test_solver_reaches_band_two(self):
        task1, task2 = task_3x3_cross(), task_5x5_cross_mercury()
        report = level_report("solver", [
            (task1, verify_drawing(task1, task1.ideal)),
            (task2, verify_drawing(task2, task2.ideal))])
        self.assertEqual(report.level, 2)
        self.assertEqual(report.solves, 2)

    def test_band_zero_only_solver(self):
        task1, task2 = task_3x3_cross(), task_5x5_cross_mercury()
        report = level_report("weak", [
            (task1, verify_drawing(task1, task1.ideal)),
            (task2, verify_drawing(task2, Drawing.empty(5, 5)))])
        self.assertEqual(report.level, 0)
        self.assertEqual(report.solves, 1)
        self.assertEqual(
            [(b.band, b.solved, b.attempted) for b in report.bands],
            [(0, 1, 1), (2, 0, 1)])


class TestLadderTasks(unittest.TestCase):
    def test_ladder_scales_with_band(self):
        tasks = ladder_tasks(seed=11, n_bands=2)
        self.assertEqual(len(tasks), 2)
        self.assertEqual([(t.width, t.height) for t in tasks],
                         [(3, 3), (4, 4)])
        self.assertEqual([difficulty_band(t) for t in tasks],
                         [0, 1])
        self.assertEqual(len({t.task_id for t in tasks}), 2)
        for task in tasks:
            self.assertGreaterEqual(len(task.rules), 2)

    def test_ladder_deterministic_for_band_zero(self):
        a = ladder_tasks(seed=11, n_bands=1)
        b = ladder_tasks(seed=11, n_bands=1)
        self.assertEqual(a[0].task_id, b[0].task_id)
        self.assertEqual(a[0], b[0])


if __name__ == "__main__":
    unittest.main()
