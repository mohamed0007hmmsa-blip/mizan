"""Tests for custom-question input (engine.custom).

Mohamed 2026-12-18: radical generalization -- ANY external
question/test with a known correct answer converted to a
symbol-drawing task; words, full texts, and multi-part answers
(parts with relations), joint verification of the whole.
"""

import json
import tempfile
import time
import unittest
from pathlib import Path

from engine.blocks import Block, Drawing
from engine.custom import (
    CUSTOM_GLYPHS, CustomSpecError, compose_custom_text,
    custom_leak_check, generate_custom_task, generate_custom_tasks,
    _text_size_px, load_custom_task, load_custom_tasks,
    normalize_answer,
    unsupported_chars, validate_custom_spec,
)
from engine.rules import check_rules
from engine.verify import verify_answer, verify_drawing

NUM = {"question": "What is 47 + 58?", "answer": "105",
       "answer_type": "number", "candidates": ["104", "106"]}


def plain_rows_of(task, drawing):
    reverse = {task.internal_symbol: task.symbol}
    if task.internal_dot and task.dot_symbol:
        reverse[task.internal_dot] = task.dot_symbol
    return ["".join(reverse.get(b.symbol, b.symbol) if b else "."
                    for b in row) for row in drawing.cells]


def erase(task, rows, n=5):
    rows = [list(r) for r in rows]
    done = 0
    for y, row in enumerate(rows):
        for x, ch in enumerate(row):
            if ch != "." and done < n:
                row[x] = "."
                done += 1
    return ["".join(r) for r in rows]


class TestSchemaValidation(unittest.TestCase):
    def assertSpecError(self, spec, fragment):
        with self.assertRaises(CustomSpecError) as ctx:
            generate_custom_task(spec)
        self.assertIn(fragment, str(ctx.exception))

    def test_unknown_key_rejected(self):
        self.assertSpecError({**NUM, "bogus": 1}, "unknown keys")

    def test_missing_and_empty_fields(self):
        self.assertSpecError({"answer": "1", "answer_type": "number"},
                             "question")
        self.assertSpecError({"question": "  ", "answer": "1",
                              "answer_type": "number"}, "question")
        self.assertSpecError({"question": "q?"}, "missing answer")
        self.assertSpecError({"question": "q?", "answer": "1"},
                             "answer_type is required")
        self.assertSpecError({**NUM, "answer": ""}, "not a plain number")

    def test_bad_types_and_values(self):
        self.assertSpecError({**NUM, "answer_type": "essay"},
                             "answer_type")
        self.assertSpecError({**NUM, "width": True}, "width must be")
        self.assertSpecError({**NUM, "width": 0}, "width must be")
        self.assertSpecError({**NUM, "scale": 0}, "scale must be")
        self.assertSpecError({**NUM, "public_count": "yes"},
                             "public_count must be a boolean")
        self.assertSpecError({**NUM, "symbol": "."}, "symbol must be")
        self.assertSpecError({**NUM, "symbol": "AB"}, "symbol must be")
        self.assertSpecError({**NUM, "symbol": "A"}, "symbol must be")
        self.assertSpecError({**NUM, "symbol": "+", "dot_symbol": "+"},
                             "must differ")
        self.assertSpecError("not json", "invalid JSON")
        self.assertSpecError([1, 2], "JSON object")

    def test_answer_type_conformance(self):
        self.assertSpecError({"question": "q?", "answer": "AB",
                              "answer_type": "letter"},
                             "not a single letter")
        self.assertSpecError({"question": "q?", "answer": "two words",
                              "answer_type": "word"}, "single word")
        self.assertSpecError({"question": "q?", "answer": "1.2.3",
                              "answer_type": "number"},
                             "not a plain number")

    def test_unsupported_chars_listed(self):
        self.assertEqual(unsupported_chars("خ€"), ["خ", "€"])
        with self.assertRaises(CustomSpecError) as ctx:
            generate_custom_task({"question": "q?", "answer": "خ€",
                                  "answer_type": "word"})
        msg = str(ctx.exception)
        self.assertIn("no glyph", msg)
        self.assertIn("'خ'", msg)
        self.assertIn("'€'", msg)

    def test_duplicate_and_ambiguous_candidates(self):
        # Case normalization makes these the identical encoding.
        self.assertSpecError(
            {"question": "Which animal purrs?", "answer": "CAT",
             "answer_type": "word", "candidates": ["cat"]},
            "duplicates the answer")
        self.assertSpecError({**NUM, "candidates": ["104", "0104"]},
                             "duplicate candidate")
        self.assertSpecError(
            {"question": "q?", "answer": "A B",
             "answer_type": "free_text", "candidates": ["A  B"]},
            "duplicates the answer")

    def test_grid_too_small(self):
        self.assertSpecError({**NUM, "width": 10, "height": 10,
                              "scale": 2}, "grid too small")
        self.assertSpecError(
            {"question": "q?", "answer": "HI", "answer_type": "word",
             "candidates": ["HELLO"], "width": 30, "height": 20,
             "scale": 2}, "candidate")

    def test_dot_symbol_required_for_dotted_arabic(self):
        self.assertSpecError(
            {"question": "q?", "answer": "ث", "answer_type": "letter",
             "dot_symbol": None}, "dot_symbol must be set")

    def test_validate_returns_normalized(self):
        norm = validate_custom_spec(
            {"question": "q?", "answer": " cat ",
             "answer_type": "word"})
        self.assertEqual(norm["answer"], "CAT")
        self.assertEqual(norm["symbol"], "+")
        self.assertTrue(norm["public_count"])


class TestNormalization(unittest.TestCase):
    def test_number_normalization(self):
        self.assertEqual(normalize_answer("007", "number"), "7")
        self.assertEqual(normalize_answer("+5", "number"), "5")
        self.assertEqual(normalize_answer("-0", "number"), "0")
        self.assertEqual(normalize_answer("1.50", "number"), "1.5")
        self.assertEqual(normalize_answer(105, "number"), "105")
        self.assertEqual(normalize_answer("-12.5", "number"), "-12.5")

    def test_text_normalization(self):
        self.assertEqual(normalize_answer("hello   world", "free_text"),
                         "HELLO WORLD")
        self.assertEqual(normalize_answer("a\nb", "free_text"), "A\nB")
        with self.assertRaises(CustomSpecError):
            normalize_answer("a\n\nb", "free_text")


class TestLeakRule(unittest.TestCase):
    def test_word_substring_leak_rejected(self):
        with self.assertRaises(CustomSpecError) as ctx:
            generate_custom_task(
                {"question": "Is the animal a Cat?",
                 "answer": "cat", "answer_type": "word"})
        self.assertIn("leaks into the question", str(ctx.exception))

    def test_free_text_phrase_leak_rejected(self):
        with self.assertRaises(CustomSpecError):
            generate_custom_task(
                {"question": "Say hello world now",
                 "answer": "HELLO WORLD", "answer_type": "free_text"})

    def test_number_standalone_token_rule(self):
        # Operand equal to the answer: leak.
        with self.assertRaises(CustomSpecError):
            generate_custom_task(
                {"question": "What is 58 + 0?", "answer": "58",
                 "answer_type": "number"})
        # Digits embedded in a longer number: not a standalone leak.
        task = generate_custom_task(
            {"question": "Round 1580 to the nearest hundred, "
                         "then subtract 1500. Result?",
             "answer": "80", "answer_type": "number"})
        self.assertEqual(custom_leak_check(task), [])

    def test_letter_standalone_not_substring(self):
        # 'b' inside words is not a leak; standalone 'B' is.
        task = generate_custom_task(
            {"question": "Which letter comes before C?",
             "answer": "B", "answer_type": "letter"})
        self.assertEqual(custom_leak_check(task), [])
        with self.assertRaises(CustomSpecError):
            generate_custom_task(
                {"question": "Is it B or C?", "answer": "B",
                 "answer_type": "letter"})

    def test_allow_answer_in_question_flag(self):
        task = generate_custom_task(
            {"question": "Is the animal a cat or a dog?",
             "answer": "CAT", "answer_type": "word",
             "candidates": ["DOG"], "allow_answer_in_question": True})
        self.assertTrue(task.leak_allowed)
        self.assertIn("WARNING", task.task.uniqueness_detail)

    def test_boilerplate_collision_uses_compact_prompt(self):
        task = generate_custom_task(
            {"question": "What verb means to sketch?",
             "answer": "draw", "answer_type": "word",
             "candidates": ["paint"]})
        self.assertEqual(task.prompt_style, "compact")
        self.assertEqual(custom_leak_check(task), [])

    def test_numeric_metadata_coincidence_avoided(self):
        # Auto height would be 18 at scale 2; answer 18 must not
        # appear as a standalone token in the prompt metadata.
        task = generate_custom_task(
            {"question": "What is 9 + 9?", "answer": "18",
             "answer_type": "number"})
        self.assertEqual(custom_leak_check(task), [])

    def test_explicit_grid_equal_to_answer_rejected(self):
        with self.assertRaises(CustomSpecError) as ctx:
            generate_custom_task({**NUM, "width": 105, "height": 40,
                                  "scale": 1})
        self.assertIn("leak-free prompt", str(ctx.exception))


class TestSingleAnswerTasks(unittest.TestCase):
    def setUp(self):
        self.task = generate_custom_task(NUM)

    def test_kind_uniqueness_ladder(self):
        self.assertEqual(self.task.kind, "custom")
        self.assertTrue(self.task.task.unique)
        self.assertIn("propagation", self.task.task.uniqueness_method)
        self.assertIn("public conditions alone do not",
                      self.task.task.uniqueness_detail)

    def test_ideal_satisfies_private_rules(self):
        bad = [r for r in check_rules(self.task.task.rules,
                                      self.task.ideal)
               if not r.satisfied]
        self.assertEqual(bad, [])
        self.assertEqual(verify_drawing(self.task.task,
                                        self.task.ideal).verdict, 1.0)

    def test_round_trip_plain_and_word_formats(self):
        result = self.task.verify_semantic_answer(
            "\n".join(self.task.ideal_plain_rows()))
        self.assertEqual(result.classification, "correct-perfect")
        self.assertEqual(result.write.verdict, 1.0)
        word = verify_answer(
            self.task.task,
            "\n".join(self.task.ideal.rows_as_text()))
        self.assertEqual(word.verdict, 1.0)

    def test_wrong_perfect_vs_correct_imperfect(self):
        wrong = self.task.candidate_ideal("104")
        result = self.task.verify_semantic_answer(
            "\n".join(plain_rows_of(self.task, wrong)))
        self.assertEqual(result.classification, "wrong-perfect")
        self.assertEqual(result.decoded_text, "104")
        self.assertFalse(result.semantic_correct)
        self.assertEqual(result.write.verdict, 0.0)

        result = self.task.verify_semantic_answer(
            "\n".join(erase(self.task, self.task.ideal_plain_rows())))
        self.assertEqual(result.classification, "correct-imperfect")
        self.assertTrue(result.semantic_correct)
        self.assertEqual(result.write.verdict, 0.0)
        self.assertGreater(result.write.content_error_rate, 0.0)

    def test_wrong_imperfect_and_undecodable(self):
        wrong = self.task.candidate_ideal("106")
        rows = erase(self.task, plain_rows_of(self.task, wrong), n=3)
        result = self.task.verify_semantic_answer("\n".join(rows))
        self.assertEqual(result.classification, "wrong-imperfect")
        self.assertEqual(result.decoded_text, "106")

        empty = ["." * self.task.task.width] * self.task.task.height
        result = self.task.verify_semantic_answer("\n".join(empty))
        self.assertEqual(result.classification, "undecodable")

    def test_public_conditions_alone_not_unique(self):
        task = self.task
        x0, y0, x1, y1 = task.bbox
        filled = list(task.ideal.filled_cells())
        empty_inside = [(x, y) for y in range(y0, y1 + 1)
                        for x in range(x0, x1 + 1)
                        if task.ideal.at(x, y) is None]
        moved = filled[1:] + [Block(
            x=empty_inside[0][0], y=empty_inside[0][1],
            color=task.color, symbol=task.internal_symbol)]
        alt = Drawing.from_cells(task.task.width, task.task.height,
                                 moved)
        self.assertNotEqual(alt, task.ideal)
        self.assertEqual(alt.n_filled, task.ideal.n_filled)
        xs = [b.x for b in alt.filled_cells()]
        ys = [b.y for b in alt.filled_cells()]
        self.assertEqual((min(xs), min(ys), max(xs), max(ys)),
                         (x0, y0, x1, y1))

    def test_json_string_input_and_int_answer(self):
        task = generate_custom_task(json.dumps(
            {"question": "What is 6 * 7?", "answer": 42,
             "answer_type": "number"}))
        self.assertEqual(task.answer_text, "42")
        # Auto candidates: nearby values enable wrong-perfect.
        self.assertIn("41", task.candidates)
        self.assertIn("43", task.candidates)

    def test_letter_auto_candidates_and_dot_symbol(self):
        task = generate_custom_task(
            {"question": "ما أول حرف؟", "answer": "ا",
             "answer_type": "letter"})
        self.assertEqual(task.dot_symbol, "-")
        wrong = task.candidate_ideal("ي")
        result = task.verify_semantic_answer(
            "\n".join(plain_rows_of(task, wrong)))
        self.assertEqual(result.classification, "wrong-perfect")
        self.assertEqual(result.decoded_text, "ي")

    def test_word_without_candidates_only_itself(self):
        task = generate_custom_task(
            {"question": "Capital of Egypt?", "answer": "CAIRO",
             "answer_type": "word"})
        self.assertEqual(task.candidates, ("CAIRO",))

    def test_decimal_and_negative_number(self):
        task = generate_custom_task(
            {"question": "What is 1 - 3.5?", "answer": "-2.5",
             "answer_type": "number", "candidates": ["2.5", "-2"]})
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")

    def test_public_count_off_and_certify_off(self):
        task = generate_custom_task({**NUM, "public_count": False},
                                    certify=False)
        self.assertNotIn("cells are filled", task.prompt)
        self.assertFalse(task.task.unique)

    def test_symbol_choice_equals_and_minus(self):
        task = generate_custom_task(
            {"question": "ما الحرف الأخير؟", "answer": "ي",
             "answer_type": "letter", "symbol": "=",
             "dot_symbol": "-", "scale": 3})
        self.assertIn("'='", task.prompt)
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")


class TestFreeText(unittest.TestCase):
    def test_space_separated_words(self):
        task = generate_custom_task(
            {"question": "Write the greeting.",
             "answer": "HELLO WORLD", "answer_type": "free_text",
             "candidates": ["HELLO THERE"]})
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")
        wrong = task.candidate_ideal("HELLO THERE")
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(plain_rows_of(task, wrong))).classification,
            "wrong-perfect")

    def test_newlines_are_lines(self):
        task = generate_custom_task(
            {"question": "Write the greeting on two lines.",
             "answer": "HELLO\nWORLD", "answer_type": "free_text"})
        self.assertTrue(task.task.unique)
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")
        # One-line form is a different composition.
        one_line, _, _ = compose_custom_text("HELLO WORLD", scale=2)
        two_line, _, _ = compose_custom_text("HELLO\nWORLD", scale=2)
        self.assertNotEqual(set(one_line), set(two_line))

    def test_wrapping_to_explicit_width(self):
        task = generate_custom_task(
            {"question": "Write the sentence.",
             "answer": "THE QUICK BROWN FOX JUMPS",
             "answer_type": "free_text", "width": 80, "scale": 1,
             "candidates": ["THE QUICK BROWN FOX RUNS"]})
        self.assertEqual(task.task.width, 80)
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")

    def test_arabic_free_text_rtl(self):
        task = generate_custom_task(
            {"question": "اكتب التحية", "answer": "سلام عليكم",
             "answer_type": "free_text"})
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")
        self.assertEqual(custom_leak_check(task), [])

    def test_mixed_arabic_latin_lines_and_digits(self):
        task = generate_custom_task(
            {"question": "Write the greeting and the year.",
             "answer": "سلام\nHELLO 2026", "answer_type": "free_text"})
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")

    def test_mixed_token_rejected(self):
        with self.assertRaises(CustomSpecError) as ctx:
            generate_custom_task(
                {"question": "q?", "answer": "سلامHELLO",
                 "answer_type": "free_text"})
        self.assertIn("mixes Arabic", str(ctx.exception))

    def test_size_mirror_matches_composition(self):
        for text in ("HELLO WORLD", "HELLO\nWORLD", "سلام عليكم",
                     "THE QUICK BROWN FOX"):
            for max_w in (None, 40, 80):
                _, w, h = compose_custom_text(
                    text, scale=3, max_width_px=max_w)
                self.assertEqual(
                    (w, h),
                    tuple(3 * x for x in _text_size_px(text, max_w)))

    def test_punctuation_glyphs_distinct(self):
        bitmaps = list(CUSTOM_GLYPHS.values())
        self.assertEqual(len(bitmaps), len(set(bitmaps)))
        task = generate_custom_task(
            {"question": "Write the equation.",
             "answer": "2+2=4.", "answer_type": "free_text"})
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")


class TestMultiPart(unittest.TestCase):
    SPEC = {
        "question": "Give the capital and its country.",
        "parts": [
            {"answer": "CAIRO", "answer_type": "word",
             "role": "capital"},
            {"answer": "EGYPT", "answer_type": "word",
             "relation": "below", "role": "country"},
        ],
        "candidates": [["CAIRO", "SUDAN"], ["LUXOR", "EGYPT"]],
    }

    def test_joint_composition_and_verification(self):
        task = generate_custom_task(self.SPEC)
        self.assertEqual(task.answer_text, "CAIRO | EGYPT")
        self.assertTrue(task.task.unique)
        self.assertIn("2 parts composed jointly", task.prompt)
        self.assertIn("part 2 below part 1", task.prompt)
        self.assertEqual(custom_leak_check(task), [])
        diag = task.verify_custom_answer(
            "\n".join(task.ideal_plain_rows()))
        self.assertEqual(diag["classification"], "correct-perfect")
        self.assertEqual(diag["verdict"], 1.0)
        self.assertTrue(all(p["exact"] for p in diag["parts"]))

    def test_wrong_part_wrong_perfect_and_located(self):
        task = generate_custom_task(self.SPEC)
        wrong = task.candidate_ideal("CAIRO | SUDAN")
        diag = task.verify_custom_answer(
            "\n".join(plain_rows_of(task, wrong)))
        self.assertEqual(diag["classification"], "wrong-perfect")
        self.assertEqual(diag["verdict"], 0.0)
        self.assertTrue(diag["parts"][0]["exact"])
        self.assertFalse(diag["parts"][1]["exact"])

    def test_relations_right_left_above_and_connect(self):
        spec = {
            "question": "Give three values in layout order.",
            "parts": [
                {"answer": "10", "answer_type": "number"},
                {"answer": "20", "answer_type": "number",
                 "relation": "right"},
                {"answer": "30", "answer_type": "number",
                 "relation": "below"},
            ],
            "connect": True,
            "candidates": [[{"answer": "10"}, {"answer": "20"},
                            {"answer": "40"}]],
        }
        task = generate_custom_task(spec)
        self.assertTrue(task.task.unique)
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")
        # Connector adds cells beyond the parts alone.
        plain = generate_custom_task({**spec, "connect": False})
        self.assertGreater(task.ideal.n_filled,
                           plain.ideal.n_filled)
        for relation in ("left", "above"):
            spec2 = {"question": "Give two values.",
                     "parts": [{"answer": "1",
                                "answer_type": "number"},
                               {"answer": "2",
                                "answer_type": "number",
                                "relation": relation}]}
            task2 = generate_custom_task(spec2)
            self.assertEqual(task2.verify_semantic_answer(
                "\n".join(task2.ideal_plain_rows())).classification,
                "correct-perfect")

    def test_part_leak_rejected(self):
        spec = {"question": "Is the capital CAIRO? Give it and "
                            "its country.",
                "parts": self.SPEC["parts"]}
        with self.assertRaises(CustomSpecError) as ctx:
            generate_custom_task(spec)
        self.assertIn("parts[0]", str(ctx.exception))

    def test_part_schema_errors(self):
        def bad(spec, fragment):
            with self.assertRaises(CustomSpecError) as ctx:
                generate_custom_task(spec)
            self.assertIn(fragment, str(ctx.exception))

        bad({**self.SPEC, "answer": "X"}, "exactly one of")
        bad({"question": "q?", "parts": [{"answer": "A"}]},
            "at least 2 parts")
        bad({"question": "q?",
             "parts": [{"answer": "A"}, {"answer": "B",
                                         "relation": "causes"}]},
            "relation")
        bad({"question": "q?",
             "parts": [{"answer": "A", "bogus": 1},
                       {"answer": "B"}]}, "unknown keys")
        bad({"question": "q?",
             "parts": [{"answer": "A", "text": "A"},
                       {"answer": "B"}]}, "both answer and text")
        bad({**self.SPEC, "candidates": [["CAIRO"]]},
            "part structure")
        bad({**self.SPEC,
             "candidates": [[{"answer": "CAIRO"},
                             {"answer": "SUDAN",
                              "relation": "right"}]]},
            "differs from answer part relation")

    def test_text_key_and_default_type(self):
        task = generate_custom_task(
            {"question": "Give the two lines.",
             "parts": [{"text": "FIRST LINE"},
                       {"text": "SECOND LINE",
                        "relation": "below"}]})
        self.assertEqual(task.answer_text, "FIRST LINE | SECOND LINE")
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")


class TestScaleAndFiles(unittest.TestCase):
    def test_200_row_generation_and_certification_timing(self):
        t0 = time.time()
        task = generate_custom_task({**NUM, "height": 200})
        elapsed = time.time() - t0
        self.assertEqual(task.task.height, 200)
        self.assertTrue(task.task.unique,
                        task.task.uniqueness_detail)
        self.assertLess(elapsed, 10.0)
        self.assertEqual(task.verify_semantic_answer(
            "\n".join(task.ideal_plain_rows())).classification,
            "correct-perfect")

    def test_explicit_200_row_scale(self):
        task = generate_custom_task(
            {**NUM, "height": 200, "scale": 27})
        self.assertEqual((task.task.height, task.scale), (200, 27))
        self.assertTrue(task.task.unique)

    def test_auto_scale_both_dimensions(self):
        task = generate_custom_task({**NUM, "width": 200,
                                     "height": 100})
        self.assertGreater(task.scale, 2)
        self.assertEqual((task.task.width, task.task.height),
                         (200, 100))
        self.assertTrue(task.task.unique)

    def test_json_file_helpers(self):
        with tempfile.TemporaryDirectory() as tmp:
            single = Path(tmp) / "one.json"
            single.write_text(json.dumps(NUM), encoding="utf-8")
            self.assertEqual(load_custom_task(single).answer_text,
                             "105")
            listing = Path(tmp) / "test.json"
            listing.write_text(json.dumps({"items": [
                NUM,
                {"question": "Capital of Egypt?",
                 "answer": "CAIRO", "answer_type": "word"},
            ]}), encoding="utf-8")
            tasks = load_custom_tasks(listing)
            self.assertEqual([t.answer_text for t in tasks],
                             ["105", "CAIRO"])
            with self.assertRaises(CustomSpecError):
                load_custom_task(listing)

    def test_finite_test_duplicate_question_rejected(self):
        with self.assertRaises(CustomSpecError):
            generate_custom_tasks([
                NUM,
                {"question": NUM["question"], "answer": "106",
                 "answer_type": "number"},
            ])


if __name__ == "__main__":
    unittest.main()
