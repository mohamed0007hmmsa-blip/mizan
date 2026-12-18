"""Tests for the content/form diagnostics in engine.verify.

Content = cells correct against the ideal AFTER form
normalisation of the raw answer rows (trailing sentence period
on a filled token stripped; a width+1 row read as one duplicated
cell/pair, best single deletion; missing rows fully wrong; extra
rows ignored for content; short rows left-aligned). Form =
fraction of rows with no form issue, denominator
max(height, n_answer_lines). Both are diagnostics alongside the
verdict, never the verdict: a content-perfect but form-flawed
answer still has verdict 0.0 / result 0.0.

Run: python3 -m unittest tests.test_content_form -v
"""

import unittest

from engine import textgen
from engine.blocks import Drawing
from engine.drawing import generate_propagation_task
from engine.verify import (
    format_drawing, task_alphabet, task_colors, verify_answer,
    verify_drawing,
)
from tests.factories import task_3x3_cross

#: The symbol-format colour codes as specified (colour -> letter).
SPEC_COLOR_CODES = {
    "red": "R", "blue": "B", "green": "G", "yellow": "Y",
    "orange": "O", "purple": "P", "black": "X", "white": "W",
}

HAS_SYMBOL_PARSER = hasattr(textgen, "parse_symbol_answer")


def encode_symbol(rows):
    """Encode canonical word-format rows in the symbol format,
    manually, from the specified colour codes (``..`` empty)."""
    lines = []
    for row in rows:
        parts = []
        for token in row.split(","):
            if token == ".":
                parts.append("..")
            else:
                color, _, symbol = token.partition("=")
                parts.append(SPEC_COLOR_CODES[color] + symbol)
        lines.append("".join(parts))
    return lines


class ContentFormCase(unittest.TestCase):
    """One propagation-unique task, expectations derived from its
    ideal rows (no hand-written answer data)."""

    @classmethod
    def setUpClass(cls):
        cls.task = generate_propagation_task(
            seed=3, width=7, height=7, family="irregular")
        assert cls.task is not None
        cls.width = cls.task.width
        cls.height = cls.task.height
        cls.total = cls.width * cls.height
        cls.ideal_rows = list(format_drawing(cls.task.ideal))


class TestPerfectAndWrong(ContentFormCase):
    def test_perfect_word_answer(self):
        result = verify_answer(self.task, self.ideal_rows)
        self.assertEqual(result.verdict, 1.0)
        self.assertEqual(result.result, 1.0)
        self.assertEqual(result.content_score, 1.0)
        self.assertEqual(result.content_cells_matching, self.total)
        self.assertEqual(result.content_cells_total, self.total)
        self.assertEqual(result.form_score, 1.0)
        self.assertEqual(result.form_issue_count, 0)

    def test_perfect_as_single_string(self):
        result = verify_answer(self.task, "\n".join(self.ideal_rows))
        self.assertEqual(result.verdict, 1.0)
        self.assertEqual(result.content_score, 1.0)
        self.assertEqual(result.form_score, 1.0)

    def test_perfect_drawing_input(self):
        for result in (verify_drawing(self.task, self.task.ideal),
                       verify_answer(self.task, self.task.ideal)):
            self.assertEqual(result.verdict, 1.0)
            self.assertEqual(result.content_score, 1.0)
            self.assertEqual(result.content_cells_matching,
                             result.cells_matching)
            self.assertEqual(result.content_cells_total,
                             result.cells_total)
            self.assertEqual(result.form_score, 1.0)
            self.assertEqual(result.form_issue_count, 0)

    def test_wrong_drawing_still_verdict_zero(self):
        # Existing semantics spot-check: an empty drawing is a
        # non-solution whatever its content diagnostic says.
        empty_rows = [",".join(["."] * self.width)] * self.height
        result = verify_answer(self.task, empty_rows)
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.result, 0.0)
        self.assertEqual(result.form_score, 1.0)
        self.assertEqual(result.form_issue_count, 0)
        empty_cells = sum(row.split(",").count(".")
                          for row in self.ideal_rows)
        self.assertEqual(result.content_cells_matching, empty_cells)
        self.assertAlmostEqual(result.content_score,
                               empty_cells / self.total)

    def test_verify_drawing_content_is_cell_match(self):
        result = verify_drawing(
            self.task, Drawing.empty(self.width, self.height))
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.content_cells_matching,
                         result.cells_matching)
        self.assertEqual(result.content_cells_total,
                         result.cells_total)
        self.assertAlmostEqual(
            result.content_score,
            result.cells_matching / result.cells_total)
        self.assertEqual(result.form_score, 1.0)
        self.assertEqual(result.form_issue_count, 0)

    def test_to_dict_carries_diagnostics(self):
        as_dict = verify_answer(self.task, self.ideal_rows).to_dict()
        self.assertEqual(as_dict["content_score"], 1.0)
        self.assertEqual(as_dict["content_cells_matching"], self.total)
        self.assertEqual(as_dict["content_cells_total"], self.total)
        self.assertEqual(as_dict["form_score"], 1.0)
        self.assertEqual(as_dict["form_issue_count"], 0)


class TestFormNormalisation(ContentFormCase):
    def test_period_contaminated_perfect(self):
        # Append a sentence period to the last FILLED token of
        # every row that has one (rows ending in the empty cell
        # '.' are left alone: '.' itself stays, by definition).
        rows = []
        contaminated = 0
        for row in self.ideal_rows:
            tokens = row.split(",")
            filled = [i for i, t in enumerate(tokens) if t != "."]
            if filled:
                tokens[filled[-1]] += "."
                contaminated += 1
            rows.append(",".join(tokens))
        self.assertGreater(contaminated, 0)
        result = verify_answer(self.task, rows)
        # Form slip: headline verdict/result/tests zeroed exactly
        # as before, but the content is perfect.
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.result, 0.0)
        if result.test_a is not None:
            self.assertEqual(result.test_a, 0.0)
        if result.test_b is not None:
            self.assertEqual(result.test_b, 0.0)
        self.assertEqual(result.content_score, 1.0)
        self.assertEqual(result.content_cells_matching, self.total)
        self.assertLess(result.form_score, 1.0)
        self.assertAlmostEqual(
            result.form_score,
            (self.height - contaminated) / self.height)
        self.assertGreater(result.form_issue_count, 0)

    def test_duplicated_cell_row(self):
        rows = list(self.ideal_rows)
        tokens = rows[-1].split(",")
        tokens.insert(2, tokens[2])  # one duplicated cell
        rows[-1] = ",".join(tokens)
        result = verify_answer(self.task, rows)
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.result, 0.0)
        self.assertEqual(result.content_score, 1.0)
        self.assertEqual(result.content_cells_matching, self.total)
        self.assertAlmostEqual(result.form_score,
                               (self.height - 1) / self.height)
        self.assertEqual(result.form_issue_count, 1)

    def test_missing_last_row(self):
        result = verify_answer(self.task, self.ideal_rows[:-1])
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.result, 0.0)
        # The missing row counts as fully wrong, empty cells too.
        self.assertEqual(result.content_cells_matching,
                         self.total - self.width)
        self.assertAlmostEqual(
            result.content_score,
            (self.total - self.width) / self.total)
        self.assertAlmostEqual(result.form_score,
                               (self.height - 1) / self.height)
        self.assertGreater(result.form_issue_count, 0)

    def test_extra_row_ignored_for_content_form_penalised(self):
        rows = self.ideal_rows + [self.ideal_rows[0]]
        result = verify_answer(self.task, rows)
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.result, 0.0)
        self.assertEqual(result.content_score, 1.0)
        self.assertAlmostEqual(result.form_score,
                               self.height / (self.height + 1))
        self.assertGreater(result.form_issue_count, 0)

    def test_short_row_left_aligned_missing_cells_wrong(self):
        rows = list(self.ideal_rows)
        rows[0] = ",".join(rows[0].split(",")[:-2])
        result = verify_answer(self.task, rows)
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.content_cells_matching,
                         self.total - 2)
        self.assertAlmostEqual(result.form_score,
                               (self.height - 1) / self.height)

    def test_genuinely_wrong_cells_exact_content(self):
        # Flip k cells to another allowed token: content must be
        # exactly 1 - k/total, form clean, verdict 0 (unique task,
        # not the ideal).
        allowed = [f"{color}={symbol}"
                   for color in task_colors(self.task)
                   for symbol in task_alphabet(self.task)] + ["."]
        rows = [row.split(",") for row in self.ideal_rows]
        k = 5
        flipped = 0
        for y in range(self.height):
            for x in range(self.width):
                if flipped >= k:
                    break
                replacement = next(t for t in allowed
                                   if t != rows[y][x])
                rows[y][x] = replacement
                flipped += 1
            if flipped >= k:
                break
        self.assertEqual(flipped, k)
        result = verify_answer(
            self.task, [",".join(row) for row in rows])
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.result, 0.0)
        self.assertEqual(result.form_score, 1.0)
        self.assertEqual(result.form_issue_count, 0)
        self.assertEqual(result.content_cells_matching,
                         self.total - k)
        self.assertAlmostEqual(result.content_score,
                               1 - k / self.total)

    def test_non_text_answer(self):
        result = verify_answer(self.task, None)
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.content_score, 0.0)
        self.assertEqual(result.content_cells_matching, 0)
        self.assertEqual(result.content_cells_total, self.total)
        self.assertEqual(result.form_score, 0.0)
        self.assertEqual(result.form_issue_count, 1)


class TestFactoryTask(unittest.TestCase):
    def test_3x3_cross_perfect_and_period(self):
        task = task_3x3_cross()
        rows = list(format_drawing(task.ideal))
        perfect = verify_answer(task, rows)
        self.assertEqual(perfect.verdict, 1.0)
        self.assertEqual(perfect.content_score, 1.0)
        self.assertEqual(perfect.form_score, 1.0)
        # Every row of the cross has a filled token; contaminate
        # the last filled token of each row with a period.
        contaminated = []
        for row in rows:
            tokens = row.split(",")
            filled = [i for i, t in enumerate(tokens) if t != "."]
            tokens[filled[-1]] += "."
            contaminated.append(",".join(tokens))
        result = verify_answer(task, contaminated)
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.result, 0.0)
        self.assertEqual(result.content_score, 1.0)
        self.assertEqual(result.form_score, 0.0)
        self.assertEqual(result.form_issue_count, 3)


@unittest.skipUnless(
    HAS_SYMBOL_PARSER,
    "engine.textgen.parse_symbol_answer not implemented yet "
    "(Worker C); symbol-format integration is implemented "
    "against the spec and activates when it lands")
class TestSymbolFormat(ContentFormCase):
    def test_symbol_perfect(self):
        rows = encode_symbol(self.ideal_rows)
        result = verify_answer(self.task, rows, format="symbol")
        self.assertEqual(result.verdict, 1.0)
        self.assertEqual(result.result, 1.0)
        self.assertEqual(result.content_score, 1.0)
        self.assertEqual(result.content_cells_matching, self.total)
        self.assertEqual(result.form_score, 1.0)
        self.assertEqual(result.form_issue_count, 0)

    def test_symbol_period_contaminated_perfect(self):
        rows = [line + "." for line in encode_symbol(self.ideal_rows)]
        result = verify_answer(self.task, rows, format="symbol")
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.result, 0.0)
        self.assertEqual(result.content_score, 1.0)
        self.assertLess(result.form_score, 1.0)
        self.assertGreater(result.form_issue_count, 0)

    def test_symbol_duplicated_pair_row(self):
        rows = encode_symbol(self.ideal_rows)
        line = rows[-1]
        rows[-1] = line[:4] + line[2:4] + line[4:]  # duplicate a pair
        self.assertEqual(len(rows[-1]), 2 * (self.width + 1))
        result = verify_answer(self.task, rows, format="symbol")
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.result, 0.0)
        self.assertEqual(result.content_score, 1.0)
        self.assertAlmostEqual(result.form_score,
                               (self.height - 1) / self.height)
        self.assertGreater(result.form_issue_count, 0)

    def test_symbol_wrong_cells(self):
        rows = encode_symbol(self.ideal_rows)
        # Blank out the whole last row: content loses exactly the
        # cells that were filled there.
        filled_last = sum(1 for t in self.ideal_rows[-1].split(",")
                          if t != ".")
        rows[-1] = ".." * self.width
        result = verify_answer(self.task, rows, format="symbol")
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.form_score, 1.0)
        self.assertEqual(result.content_cells_matching,
                         self.total - filled_last)


class TestFormatArgument(ContentFormCase):
    def test_unknown_format_rejected(self):
        with self.assertRaises(ValueError):
            verify_answer(self.task, self.ideal_rows, format="emoji")

    def test_default_format_is_word(self):
        implicit = verify_answer(self.task, self.ideal_rows)
        explicit = verify_answer(self.task, self.ideal_rows,
                                 format="word")
        self.assertEqual(implicit.verdict, explicit.verdict)
        self.assertEqual(implicit.content_score,
                         explicit.content_score)
        self.assertEqual(implicit.form_score, explicit.form_score)


class TestFullEvaluationCloseness(ContentFormCase):
    """Mohamed 2026-12-18: full evaluation -- error rate and
    closeness per answer, so models rank by who is closest, not
    only pass/fail. The pair (content error, form error) plus
    rules fraction strictly refines the old binary verdict."""

    def _period_contaminated(self):
        rows = []
        for row in self.ideal_rows:
            rows.append(row + "." if not row.endswith(",.")
                        else row)
        return rows

    def _near_miss(self, flips=5):
        rows = [row.split(",") for row in self.ideal_rows]
        flipped = 0
        for y in range(self.height):
            for x in range(self.width):
                if flipped >= flips:
                    break
                token = rows[y][x]
                if token != ".":
                    color, _, symbol = token.partition("=")
                    rows[y][x] = color + "=" + (
                        "-" if symbol == "+" else "+")
                    flipped += 1
        assert flipped == flips
        return [",".join(row) for row in rows]

    def test_error_rate_fields(self):
        perfect = verify_answer(self.task, self.ideal_rows)
        self.assertEqual(perfect.content_error_rate, 0.0)
        self.assertEqual(perfect.form_error_rate, 0.0)
        self.assertEqual(perfect.rules_satisfied_fraction, 1.0)
        period = verify_answer(self.task,
                               self._period_contaminated())
        # Worked example: verdict 0, content error 0.
        self.assertEqual(period.verdict, 0.0)
        self.assertEqual(period.content_error_rate, 0.0)
        self.assertGreater(period.form_error_rate, 0.0)
        near = verify_answer(self.task, self._near_miss(5))
        # Near miss: verdict 0, content error exactly 5/total.
        self.assertEqual(near.verdict, 0.0)
        self.assertAlmostEqual(near.content_error_rate,
                               5 / self.total)
        self.assertEqual(near.form_error_rate, 0.0)
        self.assertLess(near.rules_satisfied_fraction, 1.0)
        d = near.to_dict()
        self.assertAlmostEqual(d["content_error_rate"],
                               5 / self.total)
        self.assertIn("closeness_key", d)

    def test_closeness_ordering(self):
        perfect = verify_answer(self.task, self.ideal_rows)
        period = verify_answer(self.task,
                               self._period_contaminated())
        near = verify_answer(self.task, self._near_miss(5))
        far = verify_answer(self.task, self._near_miss(15))
        # Solved first.
        self.assertGreater(perfect.closeness_key(),
                           period.closeness_key())
        # Same verdict 0: closer (content error 0) ranks above
        # near miss, near above far -- the old binary verdict
        # alone cannot distinguish these three.
        self.assertEqual(period.verdict, near.verdict)
        self.assertEqual(near.verdict, far.verdict)
        self.assertGreater(period.closeness_key(),
                           near.closeness_key())
        self.assertGreater(near.closeness_key(),
                           far.closeness_key())
        ranked = sorted([far, near, period, perfect],
                        key=lambda r: r.closeness_key(),
                        reverse=True)
        self.assertEqual(ranked, [perfect, period, near, far])


if __name__ == "__main__":
    unittest.main()
