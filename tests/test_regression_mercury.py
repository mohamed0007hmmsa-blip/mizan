"""Regression tests from the Mercury baseline
(runs/mercury-p2-20261209.jsonl).

WRITE 101: on the old engine a DIFFERENT drawing scored 1.0
(Mercury's centred cross of '*' cells, 10/25 cells matching the
ideal, all rules satisfied). On the rebuilt engine:
  * the old rule set must NOT be issued as unique -- the loop
    must either make it unique or label it non-unique;
  * on a task issued as UNIQUE, a non-ideal drawing must score
    < 1.0 (the uniqueness guard);
  * Mercury's old drawing still satisfies every rule of the old
    rule set (the rules have not changed meaning), so the
    regression is about the uniqueness verdict, not a rewrite
    of the rule checkers.
"""

import json
import unittest
from pathlib import Path

from engine.blocks import Drawing
from engine.rules import check_rules
from engine.textgen import describe
from engine.uniqueness import check_uniqueness, enforce_uniqueness
from engine.verify import verify_drawing
from tests.factories import (
    mercury_write101_drawing, task_5x5_cross_mercury,
)

RUN_FILE = Path(__file__).resolve().parents[1] / "runs" / \
    "mercury-p2-20261209.jsonl"


class TestMercuryWrite101(unittest.TestCase):
    def test_fixture_matches_run_file(self):
        # The fixture must be an exact reconstruction of the run
        # record, not a paraphrase: rules, ideal rows, and
        # Mercury's reply are read from the file and compared.
        records = [json.loads(line)
                   for line in RUN_FILE.read_text().splitlines()
                   if line.strip()]
        write101 = next(r for r in records
                        if r["kind"] == "WRITE" and r["seed"] == 101)
        self.assertEqual(write101["engine_score"], 1.0)
        self.assertEqual(write101["size"], [5, 5])
        task = task_5x5_cross_mercury()
        self.assertEqual(
            [r.kind for r in task.rules],
            [r["kind"] for r in write101["rules"]])
        for got, recorded in zip(task.rules, write101["rules"]):
            self.assertEqual(dict(got.params), recorded["params"])
        # Ideal rows from the record, rebuilt as a drawing.
        rows = write101["ideal_rows"]
        cells = []
        from engine.blocks import Block
        for y, row in enumerate(rows):
            for x, token in enumerate(row.split(",")):
                if token == ".":
                    continue
                color, _, symbol = token.partition("=")
                cells.append(Block(x, y, color, symbol))
        self.assertEqual(
            Drawing.from_cells(5, 5, cells), task.ideal)
        # Mercury's reply from the record is the fixture drawing.
        reply_lines = write101["reply_verbatim"].splitlines()
        reply_cells = []
        for y, row in enumerate(reply_lines):
            for x, token in enumerate(row.split(",")):
                if token == ".":
                    continue
                color, _, symbol = token.partition("=")
                reply_cells.append(Block(x, y, color, symbol))
        self.assertEqual(
            Drawing.from_cells(5, 5, reply_cells),
            mercury_write101_drawing())

    def test_mercury_drawing_satisfies_old_rules(self):
        # The rule checkers have not changed meaning: Mercury's
        # drawing still satisfies every rule of the old task.
        task = task_5x5_cross_mercury()
        drawing = mercury_write101_drawing()
        bad = [r for r in check_rules(task.rules, drawing)
               if not r.satisfied]
        self.assertEqual(bad, [])
        self.assertNotEqual(drawing, task.ideal)

    def test_old_rule_set_is_not_unique(self):
        # The old rule set admits at least two drawings, so the
        # rebuilt counter must say so (not-unique), not unique.
        task = task_5x5_cross_mercury()
        report = check_uniqueness(
            task.rules, task.ideal, task.width, task.height,
            task.allowed_symbols, task.allowed_colors)
        self.assertFalse(report.unique)
        self.assertEqual(report.method, "not-unique")

    def test_loop_on_old_rules_either_unique_or_honest(self):
        # Run the loop on the old rules + old ideal. If it
        # converges to UNIQUE, Mercury's drawing must score < 1.0
        # on the issued task; if it does not converge, the task
        # must be labelled NON-UNIQUE (never issued as unique).
        task = task_5x5_cross_mercury()
        rules, report = enforce_uniqueness(
            task.rules, task.ideal, task.width, task.height,
            task.allowed_symbols, task.allowed_colors,
            shape_kind=task.shape_kind)
        if report.unique:
            issued = task_5x5_cross_mercury()
            issued.rules = tuple(rules)
            issued.unique = True
            issued.description = describe(issued)
            score = verify_drawing(
                issued, mercury_write101_drawing()).result
            self.assertLess(score, 1.0,
                            "unique task, non-ideal drawing scored 1.0")
        else:
            self.assertIn(report.method, ("not-unique", "unproven"))
            self.assertTrue(report.detail)


if __name__ == "__main__":
    unittest.main()
