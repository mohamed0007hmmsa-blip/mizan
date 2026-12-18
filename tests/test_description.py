"""Taught relative READ format: semantic acceptance + economy."""
import unittest

from engine.blocks import Block, Drawing
from engine.description import (
    canonical_description, regenerate_drawing)
from engine.drawing import generate_task
from engine.textgen import describe, read_prompt
from engine.verify import verify_read


def drawing(cells, w=5, h=5):
    return Drawing.from_cells(
        w, h, [Block(x=x, y=y, color=c, symbol=s)
               for x, y, c, s in cells])


class TestDescription(unittest.TestCase):
    def test_prompt_teaches_format_with_example(self):
        task = generate_task(seed=4, width=4, height=4)
        rp = read_prompt(task)
        self.assertIn("SHORTEST description", rp)
        self.assertIn("regenerates exactly this drawing", rp)
        self.assertIn("EXAMPLE", rp)
        self.assertIn("PARITY", rp)
        self.assertIn("economy", rp)

    def test_regenerate_operations(self):
        d = regenerate_drawing(
            "SIZE 4 3\nFILL red *\nROW 1: 1-2 .\nEND")
        self.assertEqual(d.n_filled, 10)
        d = regenerate_drawing(
            "SIZE 4 2\nROW 0-1: 0-3 *\n"
            "PARITY even=red odd=blue *\nEND")
        self.assertEqual(d.at(0, 0).color, "red")
        self.assertEqual(d.at(1, 0).color, "blue")
        d = regenerate_drawing(
            "SIZE 4 2\nROW 0: 0 red *\nMIRROR both\nEND")
        self.assertEqual(d.n_filled, 4)
        d = regenerate_drawing(
            "SIZE 4 4\nROW 0: 0 red *; 1 blue #\n"
            "ROW 1: 0 blue #; 1 red *\nTILE 2 2\nEND")
        self.assertEqual(d.n_filled, 16)

    def test_incomplete_description_rejected(self):
        with self.assertRaises(ValueError):
            regenerate_drawing(
                "SIZE 5 5\nSHAPE skyline\n"
                "RULE checkerboard even=red odd=blue\nEND")

    def test_canonical_regenerates_and_compresses(self):
        cells = [(x, y, "red", "*") for y in range(9) for x in range(9)
                 if not (x == 4 and y == 4)]
        d = drawing(cells, 9, 9)
        canon = canonical_description(d)
        self.assertEqual(regenerate_drawing(canon), d)
        self.assertLess(len(canon), 80)

    def test_semantic_acceptance_and_economy_separate(self):
        task = generate_task(seed=301, width=5, height=5)
        task.description = describe(task)
        canon = canonical_description(task.ideal)
        result = verify_read(task, canon)
        self.assertTrue(result.correct)
        self.assertEqual(result.result, 1.0)
        self.assertGreater(result.economy, 0.9)
        self.assertEqual(result.canonical_length,
                         len(" ".join(canon.split())))
        wrong = verify_read(task, "SIZE 5 5\nFILL red *\nEND")
        self.assertFalse(wrong.correct)
        self.assertEqual(wrong.economy, 0.0)


if __name__ == "__main__":
    unittest.main()
