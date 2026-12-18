"""Tests for the compositional semantic generator
(engine.compositional).

Mohamed 2026-12-18: semantic tasks must NOT be letters alone --
words and full texts intertwined/connected, verified together as
ONE composition, not each alone; sometimes single letter,
sometimes word/text/multi-part per the engine's random request;
diversity huge/infinite because seeds are infinite.  Plus the
generalization: languages Arabic/English/German, symbol
alphabets, scales, meeting/adjacency relations (beside / between
/ touching), mixed Arabic+Latin+number parts.
"""

import re
import unittest

from engine.compositional import (
    KINDS, RELATIONS, generate_compositional_custom,
    generate_compositional_task, leak_check_compositional,
    measure_distinctness, parameter_space_estimate,
)
from engine.rules import check_rules


def ideal_answer(comp):
    return "\n".join(comp.plain_rows())


MIXED_CUSTOM = [
    {"kind": "word", "text": "سلام", "language": "ar",
     "symbol": "=", "dot_symbol": "-"},
    {"kind": "word", "text": "WASSER", "language": "de",
     "relation": "beside", "symbol": "#"},
    {"kind": "number", "text": "407", "relation": "between",
     "anchor": 0, "anchor2": 1, "symbol": "*"},
    {"kind": "arithmetic", "a": 47, "b": 58, "op": "*",
     "relation": "below", "anchor": 2, "symbol": "+"},
    {"kind": "letter", "text": "ي", "language": "ar",
     "relation": "inside_frame", "anchor": 3, "symbol": "@",
     "dot_symbol": "-", "scale": 2},
]


class TestSeedGenerator(unittest.TestCase):
    def test_determinism_same_seed(self):
        a = generate_compositional_task(42)
        b = generate_compositional_task(42)
        self.assertEqual(a.prompt, b.prompt)
        self.assertEqual(a.plain_rows(), b.plain_rows())
        self.assertEqual(a.task.ideal, b.task.ideal)

    def test_distinct_seeds_mostly_distinct_measured(self):
        # Empirical distinctness over 200 seeds (full random space).
        m = measure_distinctness(200)
        self.assertEqual(m["n_seeds"], 200)
        self.assertGreaterEqual(m["distinct_ideals"], 195)
        self.assertGreaterEqual(m["distinct_prompts"], 195)

    def test_fixed_corner_seeds_collide(self):
        # REFUTATION witness for "distinct seeds always give
        # distinct tasks": n_parts=1, kinds=["letter"] has finitely
        # many outcomes, so seeds collide (pigeonhole).  Measured
        # collision: seeds 54 and 63 at time of writing; the test
        # asserts a collision exists within 500 seeds, not the
        # exact pair.
        seen = {}
        collision = None
        for seed in range(500):
            comp = generate_compositional_task(
                seed, n_parts=1, kinds=["letter"], certify=False)
            key = (comp.prompt, comp.plain_rows())
            if key in seen:
                collision = (seen[key], seed)
                break
            seen[key] = seed
        self.assertIsNotNone(collision)

    def test_mixed_kinds_and_relations_over_seeds(self):
        kinds, relations, languages = set(), set(), set()
        for seed in range(40):
            comp = generate_compositional_task(seed, certify=False)
            kinds.update(p.kind for p in comp.parts)
            relations.update(p.relation for p in comp.parts)
            languages.update(p.language for p in comp.parts)
            self.assertEqual(leak_check_compositional(comp), [])
        self.assertTrue({"letter", "word", "number", "arithmetic",
                         "text", "motif"} <= kinds)
        self.assertTrue({"below", "inside_frame", "beside",
                         "touching"} <= relations)
        self.assertTrue({"ar", "de", "en"} <= languages)

    def test_script_mixing_guaranteed(self):
        # >= 2 linguistic parts + ar & Latin allowed => both scripts.
        for seed in range(40):
            comp = generate_compositional_task(seed, certify=False)
            linguistic = [p for p in comp.parts if p.language]
            if len(linguistic) >= 2:
                langs = {p.language for p in linguistic}
                self.assertIn("ar", langs)
                self.assertTrue(langs & {"en", "de"})

    def test_single_letter_sometimes(self):
        comp = generate_compositional_task(7, n_parts=1,
                                           kinds=["letter"])
        self.assertEqual(len(comp.parts), 1)
        self.assertEqual(comp.parts[0].kind, "letter")
        self.assertTrue(comp.task.unique)

    def test_requested_grid_size_respected(self):
        comp = generate_compositional_task(11, width=160, height=80,
                                           n_parts=3)
        self.assertEqual((comp.task.width, comp.task.height),
                         (160, 80))

    def test_impossible_grid_rejected_not_clipped(self):
        with self.assertRaises(ValueError):
            generate_compositional_task(11, width=8, height=8,
                                        n_parts=4)

    def test_symbol_alphabet_and_languages_restriction(self):
        comp = generate_compositional_task(
            5, n_parts=3, languages=["de"], symbols=["#", "+"])
        for p in comp.parts:
            if p.language:
                self.assertEqual(p.language, "de")
            self.assertIn(p.symbol, ("#", "+"))


class TestJointVerification(unittest.TestCase):
    def test_ideal_scores_joint_verdict_one(self):
        comp = generate_compositional_custom(MIXED_CUSTOM)
        self.assertTrue(comp.task.unique)
        self.assertTrue(all(r.satisfied for r in
                            check_rules(comp.task.rules, comp.ideal)))
        result = comp.verify_compositional_answer(ideal_answer(comp))
        self.assertEqual(result.verdict, 1.0)
        self.assertEqual(result.wrong_parts, ())
        self.assertEqual(result.content_score, 1.0)
        self.assertEqual(result.error_rate, 0.0)

    def test_one_part_wrong_joint_zero_diagnostic_localizes(self):
        comp = generate_compositional_custom(MIXED_CUSTOM)
        rows = [list(r) for r in comp.plain_rows()]
        # Erase exactly the ink of part 2 (the number between).
        for (x, y) in comp.parts[2].ink:
            rows[y][x] = "."
        answer = "\n".join("".join(r) for r in rows)
        result = comp.verify_compositional_answer(answer)
        # Headline is JOINT: one part wrong => verdict 0, even
        # though every other part is perfect.
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.wrong_parts, (2,))
        self.assertLess(result.content_score, 1.0)
        self.assertGreater(result.error_rate, 0.0)
        for d in result.per_part:
            if d.index != 2:
                self.assertTrue(d.correct, d)

    def test_form_slip_zeroes_verdict_content_kept(self):
        comp = generate_compositional_custom(MIXED_CUSTOM)
        rows = list(comp.plain_rows())
        rows[0] = rows[0][:-1]  # one line short: form error
        result = comp.verify_compositional_answer("\n".join(rows))
        self.assertEqual(result.verdict, 0.0)
        self.assertTrue(result.form_issues)
        self.assertLess(result.form_score, 1.0)

    def test_relations_honored_in_ideal(self):
        for seed in range(30):
            comp = generate_compositional_task(seed, certify=False)
            for p in comp.parts:
                if p.relation is None or p.anchor is None:
                    continue
                a = comp.parts[p.anchor].bbox
                x0, y0, x1, y1 = p.bbox
                if p.relation == "below":
                    self.assertGreater(y0, a[3])
                elif p.relation == "above":
                    self.assertLess(y1, a[1])
                elif p.relation == "left":
                    self.assertLess(x1, a[0])
                elif p.relation in ("right", "beside"):
                    self.assertGreater(x0, a[2])
                elif p.relation in ("touching", "shared_border",
                                    "connected"):
                    self.assertEqual(x0, a[2] + 1)
                elif p.relation == "between":
                    b = comp.parts[p.anchor2].bbox
                    self.assertTrue(
                        (a[2] < x0 and x1 < b[0])
                        or (b[2] < x0 and x1 < a[0])
                        or (a[3] < y0 and y1 < b[1])
                        or (b[3] < y0 and y1 < a[1]))
                elif p.relation == "overlap_bbox":
                    self.assertTrue(x0 <= a[2] and a[0] <= x1
                                    and y0 <= a[3] and a[1] <= y1)
                elif p.relation == "interleaved":
                    self.assertGreater(x0, a[2])
                    self.assertTrue(a[1] < y0 <= a[3] < y1)
                elif p.relation == "inside_frame":
                    ix0, iy0, ix1, iy1 = p.inner_bbox
                    self.assertTrue(x0 < ix0 and y0 < iy0
                                    and ix1 < x1 and iy1 < y1)
            # No ink collision between parts.
            seen = set()
            for p in comp.parts:
                self.assertFalse(seen & set(p.ink))
                seen |= set(p.ink)

    def test_leak_check_arithmetic_answer_not_stated(self):
        comp = generate_compositional_custom(MIXED_CUSTOM)
        self.assertEqual(leak_check_compositional(comp), [])
        # 47 * 58 = 2726 must not appear as a standalone number
        # anywhere in this prompt.
        self.assertIsNone(re.search(r"(?<!\d)2726(?!\d)", comp.prompt))
        self.assertIn("compute 47 * 58", comp.prompt)
        for seed in range(30):
            comp = generate_compositional_task(seed, certify=False)
            self.assertEqual(leak_check_compositional(comp), [])
            for p in comp.parts:
                if p.kind == "arithmetic":
                    self.assertIsNone(re.search(
                        rf"(?<!\d){p.answer_text}(?!\d)", comp.prompt))

    def test_large_grid(self):
        comp = generate_compositional_task(99, width=200, height=200,
                                           n_parts=5)
        self.assertEqual((comp.task.width, comp.task.height),
                         (200, 200))
        self.assertTrue(comp.task.unique)
        result = comp.verify_compositional_answer(ideal_answer(comp))
        self.assertEqual(result.verdict, 1.0)


class TestCustomValidation(unittest.TestCase):
    def test_mixed_arabic_latin_german_number(self):
        comp = generate_compositional_custom(MIXED_CUSTOM)
        self.assertEqual([p.kind for p in comp.parts],
                         ["word", "word", "number", "arithmetic",
                          "letter"])
        self.assertEqual([p.language for p in comp.parts],
                         ["ar", "de", None, None, "ar"])
        self.assertIn("Arabic word", comp.prompt)
        self.assertIn("German word", comp.prompt)
        self.assertIn("between part 0 and part 1", comp.prompt)

    def test_validation_errors(self):
        bad_specs = [
            [],  # no parts
            [{"kind": "bogus", "text": "HELLO"}],
            [{"kind": "word", "text": "HELLO WORLD"}],  # not one word
            [{"kind": "text", "text": "HELLO"}],        # not multi-word
            [{"kind": "letter", "text": "AB"}],
            [{"kind": "number", "text": "12A"}],
            [{"kind": "word", "text": "HELLO", "language": "ar"}],
            [{"kind": "word", "text": "سلام", "language": "de"}],
            [{"kind": "word", "text": "HELLO", "language": "fr"}],
            [{"kind": "arithmetic", "a": 3, "b": 9, "op": "-"}],
            [{"kind": "arithmetic", "a": 3, "op": "+"}],
            [{"kind": "arithmetic", "text": "12"}],
            [{"kind": "motif", "motif": "spiral"}],
            [{"kind": "word", "text": "HELLO", "symbol": "."}],
            [{"kind": "word", "text": "HELLO", "symbol": "##"}],
            [{"kind": "word", "text": "HELLO", "bogus_field": 1}],
            # first part cannot be below an anchor
            [{"kind": "word", "text": "HELLO", "relation": "below"}],
            # anchor must be an earlier part
            [{"kind": "word", "text": "HELLO"},
             {"kind": "word", "text": "WORLD", "relation": "below",
              "anchor": 5}],
            # between needs anchor2
            [{"kind": "word", "text": "HELLO"},
             {"kind": "word", "text": "WORLD", "relation": "beside"},
             {"kind": "number", "text": "42", "relation": "between",
              "anchor": 0}],
            # anchor2 without between is ambiguous
            [{"kind": "word", "text": "HELLO"},
             {"kind": "word", "text": "WORLD", "relation": "below",
              "anchor": 0, "anchor2": 0}],
            [{"kind": "word", "text": "HELLO", "relation": "near"}],
        ]
        for spec in bad_specs:
            with self.assertRaises((ValueError, KeyError), msg=str(spec)):
                generate_compositional_custom(spec)

    def test_unknown_glyph_rejected(self):
        with self.assertRaises(KeyError):
            generate_compositional_custom(
                [{"kind": "word", "text": "HELLO!"}])

    def test_grid_too_small_rejected(self):
        with self.assertRaises(ValueError):
            generate_compositional_custom(MIXED_CUSTOM, width=30,
                                          height=20)

    def test_all_relations_usable_custom(self):
        # Every relation in RELATIONS appears in some valid custom
        # composition (between/touching/beside in MIXED_CUSTOM and
        # below; the rest here).
        comp = generate_compositional_custom([
            {"kind": "text", "text": "HELLO WORLD", "symbol": "#"},
            {"kind": "number", "text": "1234", "relation": "above",
             "anchor": 0, "symbol": "@"},
            {"kind": "word", "text": "نور", "language": "ar",
             "relation": "left", "anchor": 0, "symbol": "~",
             "dot_symbol": "-"},
            {"kind": "motif", "motif": "diamond", "width": 15,
             "height": 9, "relation": "overlap_bbox", "anchor": 0,
             "symbol": "*"},
            {"kind": "word", "text": "SONNE", "language": "de",
             "relation": "interleaved", "anchor": 0, "symbol": "+"},
            {"kind": "letter", "text": "ق", "language": "ar",
             "relation": "shared_border", "anchor": 4,
             "symbol": "=", "dot_symbol": "-"},
            {"kind": "letter", "text": "Z", "relation": "right",
             "anchor": 5, "symbol": "%"},
            {"kind": "motif", "motif": "cross", "width": 11,
             "height": 11, "relation": "connected", "anchor": 6,
             "symbol": "/"},
            {"kind": "letter", "text": "A", "relation": "touching",
             "anchor": 7, "symbol": "o"},
        ])
        used = {p.relation for p in comp.parts}
        self.assertTrue(
            {"overlap_bbox", "interleaved", "shared_border", "above",
             "left", "right", "connected", "touching"} <= used)
        self.assertTrue(comp.task.unique)
        result = comp.verify_compositional_answer(ideal_answer(comp))
        self.assertEqual(result.verdict, 1.0)


class TestParameterSpace(unittest.TestCase):
    def test_estimate_documented_and_large(self):
        est = parameter_space_estimate()
        self.assertGreater(est["three_part_skeleton_combinations"],
                           10 ** 12)
        self.assertEqual(set(est["per_kind_choices"]), set(KINDS))
        self.assertIn("not proven-distinct", est["note"])


if __name__ == "__main__":
    unittest.main()
