"""Tests for engine.drawing: generation, floor, determinism."""

import unittest

from engine.drawing import (
    generate_full_task, generate_task, generate_tasks,
    round_trip_self_check,
)
from engine.rules import check_rules
from engine.uniqueness import MIN_FILLED_CELLS, MIN_RULES
from engine.verify import validate_task_complete, verify_drawing


class TestGeneration(unittest.TestCase):
    def test_task_is_complete_and_ideal_scores_one(self):
        task = generate_task(seed=3, width=4, height=4)
        validate_task_complete(task)  # raises if incomplete
        self.assertEqual(verify_drawing(task, task.ideal).result, 1.0)

    def test_deterministic_same_seed(self):
        a = generate_task(seed=42, width=5, height=5)
        b = generate_task(seed=42, width=5, height=5)
        self.assertEqual(a, b)
        self.assertEqual(a.description, b.description)

    def test_different_seeds_differ(self):
        a = generate_task(seed=42, width=5, height=5)
        b = generate_task(seed=43, width=5, height=5)
        self.assertNotEqual(a, b)

    def test_minimum_strength(self):
        for seed in range(6):
            task = generate_task(seed=seed, width=4, height=4)
            self.assertGreaterEqual(len(task.rules), MIN_RULES)
            self.assertGreaterEqual(task.ideal.n_filled,
                                    MIN_FILLED_CELLS)

    def test_n_rules_below_minimum_rejected(self):
        with self.assertRaises(ValueError):
            generate_task(seed=1, width=4, height=4, n_rules=1)

    def test_grid_too_small_rejected(self):
        with self.assertRaises(ValueError):
            generate_task(seed=1, width=1, height=2)

    def test_ideal_satisfies_own_rules(self):
        for seed in range(6):
            task = generate_task(seed=seed, width=4, height=4)
            bad = [r for r in check_rules(task.rules, task.ideal)
                   if not r.satisfied]
            self.assertEqual(bad, [], f"seed {seed}: {bad}")

    def test_requested_shape_honoured(self):
        task = generate_task(seed=5, width=5, height=5,
                             shape_kind="pyramid")
        self.assertEqual(task.shape_kind, "pyramid")

    def test_requested_rule_kinds_honoured(self):
        task = generate_task(seed=5, width=5, height=5,
                             rule_kinds=("count", "symmetry"))
        kinds = {r.kind for r in task.rules}
        self.assertTrue({"count", "symmetry"} <= kinds)

    def test_unique_task_fields_consistent(self):
        task = generate_task(seed=6, width=4, height=8)
        if task.unique:
            self.assertEqual(task.uniqueness_method, "exhaustive")
            self.assertLess(task.position_rule_fraction, 0.5)
            self.assertTrue(task.uniqueness_detail)
        else:
            self.assertIn(task.uniqueness_method,
                          ("not-unique", "unproven"))
            self.assertTrue(task.uniqueness_detail)

    def test_global_only_flag(self):
        # global_only_unique, when True, must mean the task stays
        # unique with position rules removed.
        from engine.uniqueness import check_uniqueness
        for seed in range(10):
            task = generate_task(seed=seed, width=3, height=3)
            if task.global_only_unique:
                self.assertTrue(task.unique)
                rest = [r for r in task.rules
                        if r.kind != "position"]
                report = check_uniqueness(
                    rest, task.ideal, task.width, task.height,
                    task.allowed_symbols, task.allowed_colors)
                self.assertTrue(report.unique)

    def test_generate_tasks_batch(self):
        tasks = generate_tasks(3, seed=99)
        self.assertEqual(len(tasks), 3)
        self.assertEqual(len({t.task_id for t in tasks}), 3)

    def test_generate_full_task(self):
        task = generate_full_task(seed=7)
        validate_task_complete(task)

    def test_round_trip_self_check(self):
        result = round_trip_self_check(n=5, seed=21)
        self.assertEqual(result.get("mismatches", 1), 0,
                         result.get("details"))


class TestShapeFamilies(unittest.TestCase):
    def test_every_shape_family_generates(self):
        from engine.program import SHAPE_KINDS
        for kind in SHAPE_KINDS:
            task = generate_task(seed=3, width=5, height=5,
                                 shape_kind=kind)
            self.assertEqual(task.shape_kind, kind)
            self.assertEqual(
                verify_drawing(task, task.ideal).result, 1.0)


class TestGeneratorDeterminismRound6(unittest.TestCase):
    """Round 6 -- generator nondeterminism incident: the cause
    was the WALL-CLOCK budgets in engine/uniqueness.py
    (``count_solutions`` time_budget_s, ``enforce_uniqueness``
    loop_time_budget_s). Measured before the fix: the same seed
    317 issued 5 rules with ~zero time budgets and 19 rules
    with huge ones -- the budgets decided the output, so a
    fixed seed did not reproduce the same task across processes
    or under load. The fix: node budgets bound the search and
    the loop; the time parameters are accepted but never cut
    anything. These tests pin that: same seed, same task --
    whatever the budgets, whatever the call."""

    def test_seed_317_reproduces_identical_rule_set(self):
        # The incident seed, twice in-process: identical rule
        # sets (full Task equality), and the absolute count the
        # deterministic generator now issues (19 rules).
        a = generate_task(seed=317, width=5, height=5)
        b = generate_task(seed=317, width=5, height=5)
        self.assertEqual(a, b)
        self.assertEqual(len(a.rules), 19)
        self.assertEqual(
            sorted(r.kind for r in a.rules),
            sorted(r.kind for r in b.rules))

    def test_time_budgets_do_not_change_output(self):
        # The mechanism, directly: ~zero budgets vs huge budgets
        # on the same seed must issue the SAME task now (before
        # the fix the tiny-budget run issued 5 rules and the
        # huge-budget run 19, on seed 317).
        tiny = generate_task(seed=42, width=4, height=4,
                             time_budget_s=0.0001,
                             loop_time_budget_s=0.0001)
        huge = generate_task(seed=42, width=4, height=4,
                             time_budget_s=10000.0,
                             loop_time_budget_s=10000.0)
        default = generate_task(seed=42, width=4, height=4)
        self.assertEqual(tiny, huge)
        self.assertEqual(tiny, default)

    def test_seed_sweep_reproduces(self):
        # A sweep of other seeds, each called twice: identical
        # rule sets every time.
        for seed in (300, 301, 302):
            with self.subTest(seed=seed):
                a = generate_task(seed=seed, width=4, height=4)
                b = generate_task(seed=seed, width=4, height=4)
                self.assertEqual(a, b)


if __name__ == "__main__":
    unittest.main()
