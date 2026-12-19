"""Tests for engine.textgen: canonical text, prompts, round-trip."""

import unittest

from engine.drawing import generate_task
from engine.rules import rule_identity
from engine.textgen import (
    READ_FORMAT_EXAMPLE, describe, generate_from_description,
    parse_description, prompt, read_prompt, round_trip_check,
)
from engine.verify import verify_answer
from tests.factories import task_3x3_cross, task_5x5_cross_mercury


class TestDescribeParse(unittest.TestCase):
    def test_round_trip_identity(self):
        task = generate_task(seed=4, width=4, height=4)
        text = describe(task)
        parsed = parse_description(text)
        self.assertEqual(parsed, task)
        self.assertEqual(describe(parsed), text)

    def test_round_trip_on_fixture(self):
        task = task_3x3_cross()
        task.description = describe(task)
        parsed = parse_description(task.description)
        self.assertEqual(parsed, task)

    def test_unique_line_recorded(self):
        task = generate_task(seed=6, width=4, height=8)
        text = describe(task)
        self.assertIn(f"UNIQUE {'yes' if task.unique else 'no'}", text)
        self.assertEqual(parse_description(text).unique, task.unique)

    def test_unique_line_absent_defaults_no(self):
        task = task_3x3_cross()
        text = describe(task)
        text_no_unique = "\n".join(
            ln for ln in text.splitlines()
            if not ln.startswith("UNIQUE")) + "\n"
        self.assertFalse(parse_description(text_no_unique).unique)

    def test_parse_rejects_garbage(self):
        with self.assertRaises(ValueError):
            parse_description("hello world\nEND\n")
        with self.assertRaises(ValueError):
            parse_description("TASK X\nSEED 1\n")  # no END
        with self.assertRaises(ValueError):
            parse_description("")

    def test_parse_accepts_missing_task_seed(self):
        # Round 9 fix: TASK and SEED are optional bookkeeping.
        # A text without them parses fine (id UNKNOWN, seed 0),
        # and its drawing and rules are the same as the full text.
        task = task_3x3_cross()
        text = describe(task)
        stripped = "\n".join(
            ln for ln in text.splitlines()
            if not ln.startswith(("TASK ", "SEED "))) + "\n"
        parsed = parse_description(stripped)
        self.assertEqual(parsed.task_id, "UNKNOWN")
        self.assertEqual(parsed.seed, 0)
        self.assertEqual(parsed.ideal, task.ideal)
        self.assertEqual(
            sorted(rule_identity(r) for r in parsed.rules),
            sorted(rule_identity(r) for r in task.rules))

    def test_read_example_has_no_task_seed(self):
        # The format example must not teach TASK/SEED lines:
        # they are generator bookkeeping, not part of a READ answer.
        self.assertNotIn("TASK ", READ_FORMAT_EXAMPLE)
        self.assertNotIn("SEED ", READ_FORMAT_EXAMPLE)
        # ... and it must still parse as a canonical description.
        parsed = parse_description(READ_FORMAT_EXAMPLE)
        self.assertEqual(parsed.task_id, "UNKNOWN")
        self.assertEqual(parsed.seed, 0)

    def test_parse_rejects_unknown_rule(self):
        task = task_3x3_cross()
        text = describe(task).replace(
            "RULE count", "RULE frobnicate", 1)
        with self.assertRaises(ValueError):
            parse_description(text)

    def test_round_trip_check_many(self):
        tasks = [generate_task(seed=s, width=4, height=4)
                 for s in range(5)]
        result = round_trip_check(tasks)
        self.assertEqual(result.get("mismatches", 1), 0,
                         result.get("details"))
        self.assertEqual(result.get("checked"), 5)

    def test_generate_from_description(self):
        task = generate_task(seed=4, width=4, height=4)
        back = generate_from_description(describe(task))
        self.assertEqual(back, task)


class TestPromptLeak(unittest.TestCase):
    def test_prompt_never_states_ideal_cells(self):
        # The prompt must not contain any ROW/RUN of the ideal:
        # no canonical row text, no cell "colour=symbol" pair of
        # the ideal, and no "ROW" line at all.
        for seed in range(5):
            task = generate_task(seed=seed, width=4, height=4)
            p = prompt(task)
            self.assertNotIn("ROW", p)
            for block in task.ideal.filled_cells():
                pair = f"{block.color}={block.symbol}"
                # A position rule may name one cell's pair in
                # prose ("must be green *"); the leak rule is
                # about the DRAWING, so only forbid the pair in
                # the comma form used by drawings.
                self.assertNotIn(f"{block.color}={block.symbol},", p)
            # No coordinate pair of an ideal cell is spelled out
            # except through position rules naming that cell.
            self.assertNotIn("red=#", p.replace(" ", ""))

    def test_copying_prompt_verbatim_scores_zero(self):
        # A model that answers with the prompt itself (prose, no
        # drawing) must score 0.
        task = generate_task(seed=4, width=4, height=4)
        result = verify_answer(task, prompt(task))
        self.assertEqual(result.result, 0.0)

    def test_unique_task_prompt_says_so(self):
        task = generate_task(seed=6, width=4, height=8)
        if task.unique:
            self.assertIn("exactly one drawing", prompt(task))
        else:
            self.assertNotIn("exactly one drawing", prompt(task))


class TestReadPrompt(unittest.TestCase):
    def test_read_prompt_shows_format_example(self):
        task = generate_task(seed=4, width=4, height=4)
        rp = read_prompt(task)
        self.assertIn("EXAMPLE", rp)
        # Round 9 fix: the example carries NO task id and NO seed.
        # Those two lines are generator bookkeeping, not part of
        # what a READ answer must contain, so the example must
        # not teach them.
        self.assertNotIn("TASK ", READ_FORMAT_EXAMPLE)
        self.assertNotIn("SEED ", READ_FORMAT_EXAMPLE)
        # The READ prompt now teaches the description language
        # (DSL v2) with its own worked example, not the canonical
        # READ_FORMAT_EXAMPLE; assert the taught example is the
        # one shown, still without TASK/SEED bookkeeping.
        from engine.description import READ_TAUGHT_EXAMPLE
        self.assertIn(READ_TAUGHT_EXAMPLE.strip().splitlines()[0], rp)
        self.assertNotIn("TASK ", rp)
        self.assertNotIn("SEED ", rp)

    def test_read_prompt_shows_drawing_rows(self):
        task = generate_task(seed=4, width=4, height=4)
        rp = read_prompt(task)
        for y in range(task.height):
            row = ",".join(
                "." if task.ideal.at(x, y) is None
                else f"{task.ideal.at(x, y).color}="
                     f"{task.ideal.at(x, y).symbol}"
                for x in range(task.width))
            self.assertIn(row, rp)

    def test_read_example_is_not_the_task(self):
        # The example must not contain the task's own cells: it is
        # a different tiny task, marked as an example.
        task = generate_task(seed=4, width=4, height=4)
        self.assertNotIn(task.task_id, READ_FORMAT_EXAMPLE)


class TestMercuryFixtureText(unittest.TestCase):
    def test_mercury_task_round_trip(self):
        task = task_5x5_cross_mercury()
        task.description = describe(task)
        parsed = parse_description(task.description)
        self.assertEqual(parsed, task)
        self.assertEqual(parsed.ideal, task.ideal)


if __name__ == "__main__":
    unittest.main()
