"""End-to-end tests: generate -> describe -> prompt -> answer
-> verify, and drawing -> text -> drawing, on fresh tasks."""

import unittest

from engine import textgen, verify
from engine.blocks import Block, Drawing
from engine.drawing import generate_task
from engine.inference import make_inference_tasks, verify_inference
from engine.rules import check_rules
from engine.uniqueness import difficulty_floor_ok


class TestEndToEnd(unittest.TestCase):
    def test_full_write_cycle(self):
        for seed in range(5):
            task = generate_task(seed=seed, width=4, height=4)
            # The ideal, answered as text, scores 1.0.
            lines = list(verify.format_drawing(task.ideal))
            self.assertEqual(
                verify.verify_answer(task, lines).result, 1.0)
            # The canonical description round-trips.
            parsed = textgen.parse_description(textgen.describe(task))
            self.assertEqual(parsed, task)
            # The task is complete.
            verify.validate_task_complete(task)
            # The difficulty floor holds.
            ok, reason, _n, _f = difficulty_floor_ok(task)
            self.assertTrue(ok, f"seed {seed}: {reason}")

    def test_read_cycle(self):
        for seed in range(5):
            task = generate_task(seed=seed, width=4, height=4)
            task.description = textgen.describe(task)
            result = verify.verify_read(task, task.description)
            self.assertTrue(result.correct)
            self.assertEqual(result.result, 1.0)

    def test_inference_cycle(self):
        for seed in range(3):
            task = generate_task(seed=seed, width=4, height=4)
            task.description = textgen.describe(task)
            for item in make_inference_tasks(task):
                self.assertEqual(
                    verify_inference(item, item.ideal_answer).result,
                    1.0)

    def test_unique_tasks_every_mutant_below_one(self):
        # On a generated UNIQUE task, every one-cell mutant of
        # the ideal (recolour, re-symbol, remove, add) scores
        # below 1.0 -- the regression property from the Mercury
        # baseline, checked across the whole neighbourhood.
        found_unique = 0
        for seed in range(30):
            task = generate_task(seed=seed, width=3, height=3)
            if not task.unique:
                continue
            found_unique += 1
            mutants = []
            for block in task.ideal.filled_cells():
                for color in task.allowed_colors:
                    if color != block.color:
                        cells = [
                            Block(b.x, b.y,
                                  color if (b.x, b.y) == (block.x,
                                                          block.y)
                                  else b.color, b.symbol)
                            for b in task.ideal.filled_cells()]
                        mutants.append(Drawing.from_cells(
                            task.width, task.height, cells))
                for symbol in task.allowed_symbols:
                    if symbol != block.symbol:
                        cells = [
                            Block(b.x, b.y, b.color,
                                  symbol if (b.x, b.y) == (block.x,
                                                           block.y)
                                  else b.symbol)
                            for b in task.ideal.filled_cells()]
                        mutants.append(Drawing.from_cells(
                            task.width, task.height, cells))
                cells = [b for b in task.ideal.filled_cells()
                         if (b.x, b.y) != (block.x, block.y)]
                mutants.append(Drawing.from_cells(
                    task.width, task.height, cells))
            for x in range(task.width):
                for y in range(task.height):
                    if task.ideal.at(x, y) is not None:
                        continue
                    for color in task.allowed_colors:
                        for symbol in task.allowed_symbols:
                            cells = list(task.ideal.filled_cells()) + [
                                Block(x, y, color, symbol)]
                            mutants.append(Drawing.from_cells(
                                task.width, task.height, cells))
            for mutant in mutants:
                score = verify.verify_drawing(task, mutant).result
                self.assertLess(
                    score, 1.0,
                    f"seed {seed}: mutant scores {score}")
        self.assertGreaterEqual(found_unique, 1)

    def test_generation_never_asks_without_ideal(self):
        # Every generated task carries its ideal drawing and the
        # ideal satisfies every rule: the engine never asks a
        # question it cannot answer.
        for seed in range(10):
            task = generate_task(seed=seed)
            self.assertGreater(task.ideal.n_filled, 0)
            bad = [r for r in check_rules(task.rules, task.ideal)
                   if not r.satisfied]
            self.assertEqual(bad, [])


if __name__ == "__main__":
    unittest.main()
