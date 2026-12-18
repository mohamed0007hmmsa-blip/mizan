"""Tests for the symbol format in engine.textgen.

Symbols and patterns, not words: each cell is a colour letter
plus a symbol (``R-``, ``B+``), ``..`` for empty. The symbol
format is a measurement-surface variant; the word format
(``prompt`` / ``describe`` / ``read_prompt``) is unchanged.
"""

import re
import unittest

from engine.blocks import COLORS, Block, Drawing
from engine.drawing import generate_propagation_task
from engine.textgen import (
    COLOR_CODES, format_drawing_symbol, parse_symbol_answer,
    prompt, prompt_symbol,
)


def _generated_tasks():
    tasks = []
    for family, size, seed in (
            ("symmetry", 13, 11), ("irregular", 13, 12),
            ("symmetry", 25, 13), ("irregular", 25, 14)):
        task = generate_propagation_task(
            seed=seed, width=size, height=size, family=family)
        assert task is not None, (family, size, seed)
        tasks.append(task)
    return tasks


def _manual_drawing():
    # Every engine colour and several symbols, plus empty cells.
    return Drawing.from_cells(4, 3, [
        Block(x=0, y=0, color="red", symbol="-"),
        Block(x=1, y=0, color="blue", symbol="+"),
        Block(x=2, y=0, color="green", symbol="#"),
        Block(x=3, y=0, color="yellow", symbol="*"),
        Block(x=0, y=1, color="orange", symbol="o"),
        Block(x=1, y=1, color="purple", symbol="/"),
        Block(x=2, y=1, color="black", symbol="@"),
        Block(x=3, y=1, color="white", symbol="~"),
        Block(x=1, y=2, color="red", symbol="*"),
    ])


class TestColorCodes(unittest.TestCase):
    def test_codes_cover_every_engine_colour(self):
        self.assertEqual(set(COLOR_CODES), set(COLORS))
        self.assertEqual(COLOR_CODES, {
            "red": "R", "blue": "B", "green": "G", "yellow": "Y",
            "orange": "O", "purple": "P", "black": "X", "white": "W",
        })
        # One letter each, all distinct.
        self.assertEqual(len(set(COLOR_CODES.values())), len(COLOR_CODES))
        for code in COLOR_CODES.values():
            self.assertEqual(len(code), 1)


class TestRoundTrip(unittest.TestCase):
    def test_round_trip_generated_tasks(self):
        for task in _generated_tasks():
            with self.subTest(task=task.task_id):
                rows = format_drawing_symbol(task.ideal)
                self.assertEqual(len(rows), task.height)
                for row in rows:
                    self.assertEqual(len(row), 2 * task.width)
                for answer in (rows, "\n".join(rows)):
                    drawing, issues = parse_symbol_answer(
                        answer, task.width, task.height,
                        task.allowed_colors, task.allowed_symbols)
                    self.assertEqual(issues, [])
                    self.assertEqual(drawing, task.ideal)

    def test_round_trip_manual_multi_token_drawing(self):
        drawing = _manual_drawing()
        rows = format_drawing_symbol(drawing)
        self.assertEqual(rows, ("R-B+G#Y*", "OoP/X@W~", "..R*...."))
        for row in rows:
            self.assertEqual(len(row), 2 * drawing.width)
        parsed, issues = parse_symbol_answer(
            rows, drawing.width, drawing.height,
            COLORS, ("-", "+", "#", "*", "o", "/", "@", "~"))
        self.assertEqual(issues, [])
        self.assertEqual(parsed, drawing)

    def test_format_refuses_unwritable_cells(self):
        unknown_colour = Drawing.from_cells(
            1, 1, [Block(x=0, y=0, color="pink", symbol="-")])
        with self.assertRaises(ValueError):
            format_drawing_symbol(unknown_colour)
        wide_symbol = Drawing.from_cells(
            1, 1, [Block(x=0, y=0, color="red", symbol="AB")])
        with self.assertRaises(ValueError):
            format_drawing_symbol(wide_symbol)


class TestFormIssues(unittest.TestCase):
    COLORS_ = ("red", "blue", "green", "yellow")
    SYMBOLS_ = ("-", "+", "#", "*")
    ROWS = ("R-B+..", "G#Y*..")

    def parse(self, answer):
        return parse_symbol_answer(
            answer, 3, 2, self.COLORS_, self.SYMBOLS_)

    def test_clean_answer_has_no_issues(self):
        drawing, issues = self.parse(self.ROWS)
        self.assertEqual(issues, [])
        self.assertEqual(drawing.n_filled, 4)

    def test_short_row(self):
        drawing, issues = self.parse(("R-B+.", self.ROWS[1]))
        self.assertTrue(any("line 0 has 5 characters, expected 6" in i
                            for i in issues), issues)
        # Best effort: the complete cells still parse.
        self.assertEqual(drawing.at(0, 0).color, "red")
        self.assertEqual(drawing.at(1, 0).color, "blue")
        self.assertIsNone(drawing.at(2, 0))

    def test_long_row(self):
        drawing, issues = self.parse((self.ROWS[0] + "R-", self.ROWS[1]))
        self.assertTrue(any("line 0 has 8 characters, expected 6" in i
                            for i in issues), issues)
        clean, _ = self.parse(self.ROWS)
        self.assertEqual(drawing, clean)

    def test_trailing_period_is_form_issue_but_parses(self):
        drawing, issues = self.parse((self.ROWS[0] + ".", self.ROWS[1]))
        self.assertTrue(any("trailing period" in i for i in issues), issues)
        clean, _ = self.parse(self.ROWS)
        self.assertEqual(drawing, clean)

    def test_bad_colour_letter(self):
        drawing, issues = self.parse(("Z-B+..", self.ROWS[1]))
        self.assertTrue(any("unknown colour letter 'Z'" in i
                            for i in issues), issues)
        self.assertIsNone(drawing.at(0, 0))
        self.assertEqual(drawing.at(1, 0).color, "blue")

    def test_colour_letter_outside_task_colours(self):
        # O is a known letter (orange) but not a task colour here.
        drawing, issues = self.parse(("O-B+..", self.ROWS[1]))
        self.assertTrue(any("not in the task colours" in i
                            for i in issues), issues)
        self.assertIsNone(drawing.at(0, 0))

    def test_bad_symbol(self):
        drawing, issues = self.parse(("R?B+..", self.ROWS[1]))
        self.assertTrue(any("symbol '?' is not in the task alphabet" in i
                            for i in issues), issues)
        self.assertIsNone(drawing.at(0, 0))
        self.assertEqual(drawing.at(1, 0).color, "blue")

    def test_wrong_line_count(self):
        _, issues = self.parse((self.ROWS[0],))
        self.assertTrue(any("answer has 1 lines, expected 2" in i
                            for i in issues), issues)
        drawing, issues = self.parse(self.ROWS + ("R-B+..",))
        self.assertTrue(any("answer has 3 lines, expected 2" in i
                            for i in issues), issues)
        clean, _ = self.parse(self.ROWS)
        self.assertEqual(drawing, clean)

    def test_parse_never_raises_on_garbage(self):
        for garbage in (None, 42, "", [], {}, b"R-B+..",
                        [None, 7], ["R-B+..", None]):
            with self.subTest(garbage=repr(garbage)):
                drawing, issues = self.parse(garbage)
                self.assertIsInstance(drawing, Drawing)
                self.assertEqual((drawing.width, drawing.height), (3, 2))
                self.assertTrue(issues)
        # Even garbage dimensions / alphabets do not raise.
        drawing, issues = parse_symbol_answer("R-", None, "x", None, None)
        self.assertIsInstance(drawing, Drawing)
        self.assertTrue(issues)


class TestPromptSymbol(unittest.TestCase):
    def test_prompt_symbol_shape_and_no_leak(self):
        for task in _generated_tasks():
            with self.subTest(task=task.task_id):
                text = prompt_symbol(task)
                # Instruction head.
                self.assertIn("ONLY the drawing", text)
                self.assertIn(f"{task.height} lines", text)
                self.assertIn(f"exactly {2 * task.width} characters", text)
                self.assertIn("R- or B+", text)
                self.assertIn("..", text)
                self.assertIn("No commas, no spaces, no explanation", text)
                # Legend for the task colours.
                for colour in task.allowed_colors:
                    self.assertIn(f"{COLOR_CODES[colour]}={colour}", text)
                # No word-format cell tokens anywhere.
                for colour in COLORS:
                    self.assertNotIn(f"{colour}=", text)
                # Never the ideal cells: no symbol-format ideal row
                # and no canonical ideal row may appear.
                for row in format_drawing_symbol(task.ideal):
                    self.assertNotIn(row, text)
                for row in task.ideal.rows_as_text():
                    self.assertNotIn(row, text)
                # No generator bookkeeping.
                self.assertNotIn("TASK ", text)
                self.assertNotIn("SEED ", text)
                # Unique sentence inherited from the body.
                if task.unique:
                    self.assertIn(
                        "There is exactly one drawing that satisfies "
                        "all the rules.", text)
                # The body speaks in codes: no colour word survives
                # past the head (the legend lives in the head).
                body = text.split("\n\n", 1)[1]
                for colour in COLORS:
                    self.assertIsNone(
                        re.search(rf"\b{colour}\b", body),
                        f"colour word {colour!r} left in body: {body!r}")

    def test_prompt_symbol_body_uses_codes(self):
        task = _generated_tasks()[0]
        body = prompt_symbol(task).split("\n\n", 1)[1]
        # Alphabet list: "colours: red, blue, green, yellow" -> codes.
        self.assertIn("colours: R, B, G, Y", body)

    def test_word_prompt_unchanged_sanity(self):
        task = _generated_tasks()[0]
        word_prompt = prompt(task)
        self.assertIn("Use only these colours: red, blue, green, yellow.",
                      word_prompt)
        self.assertIn("colour", word_prompt)
        # The symbol prompt is a variant, not a replacement.
        self.assertNotEqual(prompt_symbol(task), word_prompt)


if __name__ == "__main__":
    unittest.main()
