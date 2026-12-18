"""Tests for multi-colour/multi-symbol propagation content and
the combined-coupling families (Worker B, 2026-12-18).

Contract under test (engine/drawing.py propagation section):

* ``generate_propagation_task(..., content="multi")`` for
  symmetry/tiling/pyramid: ideal uses >=2 colours AND >=2
  symbols (correlated checkerboard), uniqueness proven by
  ``prove_unique`` (unique=True, method="propagation"), ideal
  satisfies every rule, generation < 2s per task at 41x41.
* Combined families "symmetry_tiling" and
  "symmetry_irregular" (explicit only, always multi): same
  assertions, plus both coupling rule kinds present.
* Old behaviour preserved: content="single" (and the default)
  reproduce the same task_id / ideal / rules for a fixed seed,
  and the ideal stays single-token.
* Refutations / honest limits: multi symmetry on an even x
  even grid returns None (checkerboard is mirror-invariant
  only across an odd dimension -- never a non-unique task);
  content="single" for a combined family and content="multi"
  for family="irregular" raise ValueError; an unknown content
  raises ValueError; deviations for a non-irregular family
  still raises ValueError, while symmetry_irregular accepts it.

No mock data: every task comes from the engine's own generator
and every verdict is re-checked with prove_unique / check_rules.
"""

import sys
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from engine.drawing import generate_propagation_task  # noqa: E402
from engine.program import SHAPE_KINDS  # noqa: E402
from engine.propagate import prove_unique  # noqa: E402
from engine.rules import check_rules  # noqa: E402

SEEDS = (1, 7)
SIZES = (25, 33, 41)


def _assert_multi_task(case, task, label):
    case.assertIsNotNone(task, f"{label}: generation returned None")
    case.assertTrue(task.unique, f"{label}: not unique")
    case.assertEqual(task.uniqueness_method, "propagation",
                     f"{label}: method={task.uniqueness_method}")
    case.assertIn(task.shape_kind, SHAPE_KINDS,
                  f"{label}: shape_kind={task.shape_kind}")
    case.assertGreaterEqual(len(task.ideal.colors_used()), 2,
                            f"{label}: colours={task.ideal.colors_used()}")
    case.assertGreaterEqual(len(task.ideal.symbols_used()), 2,
                            f"{label}: symbols={task.ideal.symbols_used()}")
    case.assertTrue(
        all(r.satisfied for r in check_rules(task.rules, task.ideal)),
        f"{label}: ideal violates its own rules")
    # Independent re-proof, not just the generator's claim.
    result = prove_unique(task.rules, task.ideal, task.width,
                          task.height, task.allowed_colors,
                          task.allowed_symbols)
    case.assertEqual(result.status, "proven",
                     f"{label}: re-proof status={result.status} "
                     f"forced={result.cells_forced}/{result.cells_total}")
    case.assertLess(task.position_rule_fraction, 0.5,
                    f"{label}: position fraction "
                    f"{task.position_rule_fraction}")
    return task


def _timed_generate(case, label, **kwargs):
    t0 = time.monotonic()
    task = generate_propagation_task(**kwargs)
    elapsed = time.monotonic() - t0
    case.assertLess(elapsed, 2.0,
                    f"{label}: generation took {elapsed:.2f}s")
    return task


class TestMultiContentFamilies(unittest.TestCase):
    def test_multi_symmetry_tiling_pyramid(self):
        for family in ("symmetry", "tiling", "pyramid"):
            for size in SIZES:
                for seed in SEEDS:
                    label = f"{family}/multi {size}x{size} seed={seed}"
                    with self.subTest(label=label):
                        task = _timed_generate(
                            self, label, seed=seed, width=size,
                            height=size, family=family, content="multi")
                        _assert_multi_task(self, task, label)
                        kinds = {r.kind for r in task.rules}
                        coupling = {"symmetry": "symmetry",
                                    "tiling": "tiling",
                                    "pyramid": "construction"}[family]
                        self.assertIn(coupling, kinds, label)
                        self.assertIn("adjacency_ban", kinds, label)
                        self.assertIn("equal_division", kinds, label)


class TestCombinedFamilies(unittest.TestCase):
    def test_symmetry_tiling(self):
        for size in (33, 41):
            for seed in SEEDS:
                label = f"symmetry_tiling {size}x{size} seed={seed}"
                with self.subTest(label=label):
                    task = _timed_generate(
                        self, label, seed=seed, width=size, height=size,
                        family="symmetry_tiling")
                    _assert_multi_task(self, task, label)
                    kinds = {r.kind for r in task.rules}
                    self.assertIn("symmetry", kinds, label)
                    self.assertIn("tiling", kinds, label)
                    self.assertEqual(task.shape_kind, "rectangle_solid")

    def test_symmetry_irregular(self):
        for seed in SEEDS:
            label = f"symmetry_irregular 33x33 seed={seed}"
            with self.subTest(label=label):
                task = _timed_generate(
                    self, label, seed=seed, width=33, height=33,
                    family="symmetry_irregular")
                _assert_multi_task(self, task, label)
                kinds = {r.kind for r in task.rules}
                self.assertIn("symmetry", kinds, label)
                self.assertIn("exclusion", kinds, label)
                self.assertEqual(task.shape_kind, "irregular")

    def test_symmetry_irregular_deviations_accepted(self):
        task = _timed_generate(
            self, "symmetry_irregular deviations=8", seed=3,
            width=33, height=33, family="symmetry_irregular",
            deviations=8)
        _assert_multi_task(self, task, "symmetry_irregular dev=8")
        self.assertIn("deviations_applied=8", task.uniqueness_detail)


class TestSingleContentPreserved(unittest.TestCase):
    def test_default_equals_explicit_single(self):
        for family in ("symmetry", "tiling", "pyramid"):
            with self.subTest(family=family):
                default = generate_propagation_task(
                    seed=42, width=25, height=25, family=family)
                single = generate_propagation_task(
                    seed=42, width=25, height=25, family=family,
                    content="single")
                self.assertIsNotNone(default)
                self.assertIsNotNone(single)
                self.assertEqual(default.task_id, single.task_id)
                self.assertEqual(
                    sorted(b.key for b in default.ideal.filled_cells()),
                    sorted(b.key for b in single.ideal.filled_cells()))
                self.assertEqual(
                    [(r.kind, r.params) for r in default.rules],
                    [(r.kind, r.params) for r in single.rules])
                # Single content really is single-token.
                self.assertEqual(len(single.ideal.colors_used()), 1)
                self.assertEqual(len(single.ideal.symbols_used()), 1)


class TestRefutationsAndLimits(unittest.TestCase):
    def test_multi_symmetry_even_by_even_returns_none(self):
        # Checkerboard mirror-invariance needs an odd dimension;
        # even x even must fail honestly (None), never issue a
        # non-unique or single-token task under content="multi".
        task = generate_propagation_task(
            seed=1, width=24, height=24, family="symmetry",
            content="multi")
        self.assertIsNone(task)
        task = generate_propagation_task(
            seed=1, width=24, height=24, family="symmetry_tiling")
        self.assertIsNone(task)

    def test_multi_symmetry_one_odd_dimension_works(self):
        task = _timed_generate(
            self, "symmetry/multi 24x25", seed=1, width=24, height=25,
            family="symmetry", content="multi")
        _assert_multi_task(self, task, "symmetry/multi 24x25")

    def test_content_misuse_raises(self):
        with self.assertRaises(ValueError):
            generate_propagation_task(
                seed=1, width=25, height=25,
                family="symmetry_tiling", content="single")
        with self.assertRaises(ValueError):
            generate_propagation_task(
                seed=1, width=25, height=25,
                family="symmetry_irregular", content="single")
        with self.assertRaises(ValueError):
            generate_propagation_task(
                seed=1, width=25, height=25, family="irregular",
                content="multi")
        with self.assertRaises(ValueError):
            generate_propagation_task(
                seed=1, width=25, height=25, family="symmetry",
                content="rainbow")
        with self.assertRaises(ValueError):
            generate_propagation_task(
                seed=1, width=25, height=25, family="symmetry",
                content="multi", deviations=4)


if __name__ == "__main__":
    unittest.main()
