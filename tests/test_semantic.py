"""Tests for semantic drawing tasks (engine.semantic).

Mohamed 2026-12-18: merge linguistic/knowledge reasoning into the
drawing -- compute and draw the result, draw Arabic ي with = and
-, large grids, exactly one correct solution under the stated
conditions, finer measurement (wrong answer drawn perfectly vs
right answer drawn imperfectly).
"""

import time
import unittest

from engine.blocks import Block, Drawing
from engine.rules import check_rules
from engine.semantic import (
    ARABIC_GLYPHS, GLYPHS, compose_text, decode_semantic,
    generate_arithmetic_task, generate_glyph_task,
    generate_word_task, glyph_rows, leak_check,
    render_text_drawing,
)
from engine.verify import verify_answer, verify_drawing


def plain_rows(sem):
    reverse = {sem.internal_symbol: sem.symbol}
    if sem.internal_dot and sem.dot_symbol:
        reverse[sem.internal_dot] = sem.dot_symbol
    return ["".join(reverse.get(b.symbol, b.symbol) if b else "."
                    for b in row) for row in sem.ideal.cells]


class TestGlyphTable(unittest.TestCase):
    def test_digits_and_latin_complete(self):
        for ch in "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ":
            rows = glyph_rows(ch)
            self.assertEqual(len(rows), 7)
            self.assertTrue(all(len(r) == 5 for r in rows))

    def test_arabic_starter_set_including_ya(self):
        self.assertIn("ي", ARABIC_GLYPHS)
        self.assertGreaterEqual(len(ARABIC_GLYPHS), 20)
        for ch in ARABIC_GLYPHS:
            rows = glyph_rows(ch)
            self.assertEqual(len(rows), 9)
            self.assertTrue(all(len(r) == 7 for r in rows))

    def test_ya_two_dots_one_row_below_body(self):
        rows = glyph_rows("ي")
        dot_rows = [i for i, r in enumerate(rows) if "o" in r]
        self.assertEqual(len(dot_rows), 1)          # one row only
        self.assertEqual(rows[dot_rows[0]].count("o"), 2)
        body_rows = [i for i, r in enumerate(rows) if "#" in r]
        self.assertLess(max(body_rows), dot_rows[0])  # below body

    def test_glyphs_pairwise_distinct_within_script(self):
        for script in ("0123456789",
                       "ABCDEFGHIJKLMNOPQRSTUVWXYZ",
                       ARABIC_GLYPHS):
            seen = {}
            for ch in script:
                self.assertNotIn(GLYPHS[ch], seen,
                                 f"{ch} duplicates {seen.get(GLYPHS[ch])}")
                seen[GLYPHS[ch]] = ch

    def test_unknown_glyph_raises(self):
        with self.assertRaises(KeyError):
            glyph_rows("€")


class TestComposition(unittest.TestCase):
    def test_compose_scale_and_size(self):
        cells, w, h = compose_text("105", scale=2)
        self.assertEqual((w, h), ((5 * 3 + 2) * 2, 14))
        self.assertTrue(cells)

    def test_distinct_answers_distinct_ideals(self):
        ideals = {}
        for text in ("104", "105", "106", "15", "1005"):
            drawing, _ = render_text_drawing(text, 80, 20, scale=2)
            self.assertNotIn(drawing, ideals.values())
            ideals[text] = drawing

    def test_arabic_rtl_order(self):
        # First Arabic character sits at the right.
        cells, w, _ = compose_text("يب", scale=1)
        ya_cells, _, _ = compose_text("ي", scale=1)
        right = {(x - (w - 7), y) for (x, y) in cells if x >= w - 7}
        self.assertEqual(right, set(ya_cells))

    def test_render_never_clips(self):
        with self.assertRaises(ValueError):
            render_text_drawing("105", 10, 10, scale=2)


class TestArithmeticTask(unittest.TestCase):
    def setUp(self):
        self.sem = generate_arithmetic_task(47, 58)

    def test_answer_and_uniqueness_certified(self):
        self.assertEqual(self.sem.answer_text, "105")
        self.assertTrue(self.sem.task.unique)
        self.assertIn("propagation", self.sem.task.uniqueness_method)

    def test_ideal_satisfies_private_rules_and_verifies(self):
        bad = [r for r in check_rules(self.sem.task.rules,
                                      self.sem.ideal)
               if not r.satisfied]
        self.assertEqual(bad, [])
        self.assertEqual(verify_drawing(self.sem.task,
                                        self.sem.ideal).verdict, 1.0)

    def test_prompt_asks_question_without_answer(self):
        self.assertIn("47 + 58", self.sem.prompt)
        self.assertEqual(leak_check(self.sem), [])

    def test_round_trip_plain_and_word_formats(self):
        result = self.sem.verify_semantic_answer(
            "\n".join(plain_rows(self.sem)))
        self.assertEqual(result.classification, "correct-perfect")
        self.assertEqual(result.write.verdict, 1.0)
        word = verify_answer(self.sem.task,
                             "\n".join(self.sem.ideal.rows_as_text()))
        self.assertEqual(word.verdict, 1.0)

    def test_wrong_answer_drawn_perfectly(self):
        wrong = self.sem.candidate_ideal("104")
        rows = ["".join("+" if b else "." for b in row)
                for row in wrong.cells]
        result = self.sem.verify_semantic_answer("\n".join(rows))
        self.assertEqual(result.classification, "wrong-perfect")
        self.assertFalse(result.semantic_correct)
        self.assertEqual(result.decoded_text, "104")
        self.assertEqual(result.write.verdict, 0.0)

    def test_right_answer_drawn_imperfectly(self):
        rows = [list(r) for r in plain_rows(self.sem)]
        # Erase a few filled cells: drawing slip, right answer.
        erased = 0
        for y, row in enumerate(rows):
            for x, ch in enumerate(row):
                if ch == "+" and erased < 5:
                    row[x] = "."
                    erased += 1
        result = self.sem.verify_semantic_answer(
            "\n".join("".join(r) for r in rows))
        self.assertEqual(result.classification, "correct-imperfect")
        self.assertTrue(result.semantic_correct)
        self.assertEqual(result.write.verdict, 0.0)
        self.assertGreater(result.write.content_error_rate, 0.0)
        self.assertLess(result.write.content_error_rate, 0.05)

    def test_public_conditions_alone_not_unique(self):
        # Witness: move one filled cell to an empty cell inside the
        # bounding box -- same count, same bbox, same symbol,
        # different drawing.  Public conditions do not pin glyph.
        sem = self.sem
        x0, y0, x1, y1 = sem.bbox
        filled = list(sem.ideal.filled_cells())
        empty_inside = [(x, y) for y in range(y0, y1 + 1)
                        for x in range(x0, x1 + 1)
                        if sem.ideal.at(x, y) is None]
        self.assertTrue(empty_inside)
        moved = filled[1:]
        ex, ey = empty_inside[0]
        moved.append(Block(x=ex, y=ey, color=sem.color,
                           symbol=sem.internal_symbol))
        alt = Drawing.from_cells(sem.task.width, sem.task.height,
                                 moved)
        self.assertNotEqual(alt, sem.ideal)
        self.assertEqual(alt.n_filled, sem.ideal.n_filled)
        xs = [b.x for b in alt.filled_cells()]
        ys = [b.y for b in alt.filled_cells()]
        self.assertEqual((min(xs), min(ys), max(xs), max(ys)),
                         (x0, y0, x1, y1))


class TestGlyphTask(unittest.TestCase):
    def test_ya_task(self):
        sem = generate_glyph_task("ي")
        self.assertTrue(sem.task.unique)
        self.assertIn("'='", sem.prompt)
        self.assertIn("'-'", sem.prompt)
        self.assertIn("single row", sem.prompt)
        self.assertEqual(leak_check(sem), [])
        result = sem.verify_semantic_answer(
            "\n".join(plain_rows(sem)))
        self.assertEqual(result.classification, "correct-perfect")

    def test_wrong_letter_perfect(self):
        sem = generate_glyph_task("ي")
        wrong = sem.candidate_ideal("ب")
        rows = []
        for row in wrong.cells:
            rows.append("".join(
                "=" if b and b.symbol == sem.internal_symbol
                else "-" if b else "." for b in row))
        result = sem.verify_semantic_answer("\n".join(rows))
        self.assertEqual(result.classification, "wrong-perfect")
        self.assertEqual(result.decoded_text, "ب")


class TestScale(unittest.TestCase):
    def test_large_grids_fast_and_certified(self):
        for height, scale in ((50, 6), (100, 13), (200, 27)):
            t0 = time.time()
            sem = generate_word_task("105", scale=scale,
                                     height=height)
            elapsed = time.time() - t0
            self.assertEqual(sem.task.height, height)
            self.assertTrue(sem.task.unique, (height, sem.task.
                                               uniqueness_detail))
            self.assertLess(elapsed, 5.0, (height, elapsed))
            result = sem.verify_semantic_answer(
                "\n".join(plain_rows(sem)))
            self.assertEqual(result.classification, "correct-perfect")

    def test_explicit_width_height(self):
        sem = generate_arithmetic_task(1, 1, symbol="+", scale=4,
                                       width=60, height=200)
        self.assertEqual((sem.task.width, sem.task.height), (60, 200))
        self.assertEqual(sem.answer_text, "2")
        self.assertTrue(sem.task.unique)


class TestDecode(unittest.TestCase):
    def test_empty_drawing_undecodable(self):
        sem = generate_arithmetic_task(47, 58)
        empty = Drawing.empty(sem.task.width, sem.task.height)
        decoded, _ = decode_semantic(sem, empty)
        self.assertIsNone(decoded)


if __name__ == "__main__":
    unittest.main()
