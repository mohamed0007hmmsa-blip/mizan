"""Tests for engine.planning (Project 2 port): maze + Blocksworld-lite.

Confirms every ported function: reference = 100, one illegal move = 0,
longer legal plan = 100*optimal/actual, generated tasks are fresh and
solvable, Spearman handles ties and returns None below 3 models.
"""

import unittest

from engine.planning import (
    PlanningTaskGenerator,
    _bw_apply,
    _bw_bfs,
    _bfs_shortest,
    _carve_maze,
    _parse_bw_moves,
    _parse_maze_moves,
    _simulate_maze,
    score_planning,
    spearman,
)


class TestMaze(unittest.TestCase):
    def test_reference_scores_100(self):
        gen = PlanningTaskGenerator(seed=11)
        for band in ("small", "medium"):
            t = gen.next_task(band)
            self.assertEqual(score_planning(t.reference_solution, t)["score"], 100.0)

    def test_one_illegal_move_scores_0(self):
        gen = PlanningTaskGenerator(seed=11)
        t = gen.next_task("small")
        # "U" from the start cell (1,1) hits the wall row 0.
        bad = "U\n" + t.reference_solution
        self.assertEqual(score_planning(bad, t)["score"], 0.0)

    def test_never_reaching_scores_0(self):
        gen = PlanningTaskGenerator(seed=11)
        t = gen.next_task("small")
        self.assertEqual(score_planning("R", t)["score"], 0.0)

    def test_longer_legal_plan_partial(self):
        # Hand-built 3x3 open grid: S at (1,1), G at (5,5) with no walls.
        grid = [["#"] * 7 for _ in range(7)]
        for y in range(1, 6):
            for x in range(1, 6):
                grid[y][x] = " "
        grid[1][1] = "S"
        grid[5][5] = "G"
        path = _bfs_shortest(grid, (1, 1), (5, 5))
        self.assertEqual(len(path), 8)
        # Detour that never passes through the goal early: R R R D L D R R D D
        # = 10 moves, reaching G only on the last move.
        from engine.planning import PlanningTask
        t = PlanningTask(task_id="t", kind="maze", band="small", size=3,
                         reference_solution="\n".join(path),
                         reference_moves=path, optimal_length=8,
                         expected={"grid": ["".join(r) for r in grid],
                                   "start": [1, 1], "goal": [5, 5],
                                   "optimal_length": 8})
        res = score_planning("R\nR\nR\nD\nL\nD\nR\nR\nD\nD", t)
        self.assertTrue(res["reached_goal"])
        self.assertEqual(res["score"], 80.0)

    def test_generated_mazes_fresh_and_solvable(self):
        gen = PlanningTaskGenerator(seed=42)
        seen = set()
        for _ in range(6):
            t = gen.next_task("small")
            self.assertNotIn(tuple(t.expected["grid"]), seen)
            seen.add(tuple(t.expected["grid"]))
            self.assertEqual(score_planning(t.reference_solution, t)["score"], 100.0)


class TestBlocksworld(unittest.TestCase):
    def test_reference_scores_100(self):
        gen = PlanningTaskGenerator(seed=11)
        for _ in range(4):
            t = gen.next_task("large")
            self.assertEqual(t.kind, "blocksworld")
            self.assertGreaterEqual(t.optimal_length, 3)
            self.assertEqual(score_planning(t.reference_solution, t)["score"], 100.0)

    def test_illegal_move_scores_0(self):
        gen = PlanningTaskGenerator(seed=11)
        t = gen.next_task("large")
        # Move a block that is not on top (or onto a non-top block):
        # take the first reference move's block and move it onto itself.
        first = t.reference_moves[0]
        bad = f"move {first[0]} onto {first[0]}"
        self.assertEqual(score_planning(bad, t)["score"], 0.0)

    def test_never_reaching_scores_0(self):
        gen = PlanningTaskGenerator(seed=11)
        t = gen.next_task("large")
        self.assertEqual(score_planning("move A to table", t)["score"], 0.0)

    def test_bfs_optimality(self):
        start = [("A", "B"), ("C",)]
        goal = [("C", "A", "B")]
        plan = _bw_bfs(start, goal)
        self.assertIsNotNone(plan)
        stacks = [list(s) for s in start]
        for mv in plan:
            stacks = _bw_apply(stacks, mv)
            self.assertIsNotNone(stacks)
        from engine.planning import _state_key
        self.assertEqual(_state_key(stacks), _state_key(goal))

    def test_parse_variants(self):
        moves = _parse_bw_moves("move A onto B\nmove C to table\nMove D on E")
        self.assertEqual(moves, [("A", "B"), ("C", "table"), ("D", "E")])


class TestSpearman(unittest.TestCase):
    def test_perfect_positive(self):
        self.assertEqual(spearman({"a": 90.0, "b": 50.0, "c": 10.0},
                                  {"a": 80.0, "b": 40.0, "c": 0.0}), 1.0)

    def test_perfect_negative(self):
        self.assertEqual(spearman({"a": 90.0, "b": 50.0, "c": 10.0},
                                  {"a": 0.0, "b": 40.0, "c": 80.0}), -1.0)

    def test_ties_average_ranks(self):
        # a and b tie on the drawing side (rank 1.5 each); planning ranks
        # a=1, b=2, c=3. d^2 = 0.25+0.25 = 0.5; rho = 1 - 6*0.5/(3*8) = 0.875.
        v = spearman({"a": 50.0, "b": 50.0, "c": 10.0},
                     {"a": 80.0, "b": 40.0, "c": 0.0})
        self.assertAlmostEqual(v, 0.875)

    def test_too_few_models(self):
        self.assertIsNone(spearman({"a": 1.0, "b": 2.0}, {"a": 1.0, "b": 2.0}))


if __name__ == "__main__":
    unittest.main()
