"""Tests for orthogonal parameter axes (engine.axes).

Mohamed 2026-12-18: languages/scripts x drawing alphabets x
non-uniform scale x layout x meeting relations x content, chosen
randomly per seed; examples are concepts, not literal specs.
"""

import unittest

from engine.axes import (
    Alphabet, AxesSpec, Segment, auto_segments, axis_summary,
    between_columns, between_rows, build_axes_task,
    check_between_columns, check_between_rows, check_inside_frame,
    check_letter_beside_symbol, check_parts_touching,
    compose_segments, compose_text_axes, distinctness_battery,
    generate_axes_task, get_script, glyph_rows_axes, inside_frame,
    letter_beside_symbol, list_scripts, one_symbol,
    parameter_space_size, parts_touching, parts_touching_detail,
    register_script, symbol_letter, two_symbol, unregister_script,
)
from engine.rules import check_rules


def build(spec, seed=0, certify=True):
    return build_axes_task(spec, seed=seed, certify=certify)


class TestScriptRegistry(unittest.TestCase):
    def test_builtin_scripts(self):
        self.assertEqual(list_scripts()[:5],
                         ("arabic", "latin", "german", "digits",
                          "punctuation"))
        self.assertTrue(get_script("arabic").rtl)
        for ch in "ÄÖÜäöüß":
            self.assertIn(ch, get_script("german").glyphs)
        for ch in "abcdefghijklmnopqrstuvwxyz":
            self.assertIn(ch, get_script("latin").glyphs)
        for ch in "0123456789":
            self.assertIn(ch, get_script("digits").glyphs)
        for ch in ".,!?:;'\"()/+-=*":
            self.assertIn(ch, get_script("punctuation").glyphs)
        # Arabic reused from semantic.py, incl. ي dots below body.
        rows = glyph_rows_axes("ي", "arabic")
        self.assertEqual([r.count("o") for r in rows if "o" in r], [2])

    def test_bitmaps_distinct_within_and_across_scripts(self):
        for name in list_scripts():
            glyphs = get_script(name).glyphs
            self.assertEqual(len(set(glyphs.values())), len(glyphs),
                             name)
        seen = {}
        for name in list_scripts():
            for ch, rows in get_script(name).glyphs.items():
                if rows in seen:
                    # Same bitmap only for the same character
                    # (German shares Latin letters).
                    self.assertEqual(seen[rows], ch)
                seen.setdefault(rows, ch)

    def test_register_new_script_and_use_it(self):
        register_script("test-greek", {
            "α": (".##.", "#..#", "####", "#..#"),
            "β": ("###.", "#..#", "###.", "#..#", "###."),
        })
        try:
            composed = compose_segments([("test-greek", "αβ")])
            self.assertTrue(composed.cells)
            self.assertEqual(glyph_rows_axes("α", "test-greek")[0],
                             ".##.")
        finally:
            unregister_script("test-greek")
        with self.assertRaises(KeyError):
            get_script("test-greek")

    def test_registry_rejections(self):
        # Duplicate bitmap within a script: ambiguous.
        with self.assertRaises(ValueError):
            register_script("test-dup", {
                "α": ("#.", ".#"), "β": ("#.", ".#")})
        # Same character, different bitmap than an existing script.
        with self.assertRaises(ValueError):
            register_script("test-ambig", {"A": ("#",)})
        # Inkless non-space glyph.
        with self.assertRaises(ValueError):
            register_script("test-blank", {"α": ("..", "..")})
        # Non-rectangular / illegal ink.
        with self.assertRaises(ValueError):
            register_script("test-shape", {"α": ("##", "#")})
        with self.assertRaises(ValueError):
            register_script("test-ink", {"α": ("#x", "..")})
        # Re-registering a builtin without replace.
        with self.assertRaises(ValueError):
            register_script("latin", {"A": ("#",)})
        with self.assertRaises(ValueError):
            unregister_script("latin")
        for name in ("test-dup", "test-ambig", "test-blank",
                     "test-shape", "test-ink"):
            self.assertNotIn(name, list_scripts())

    def test_unknown_glyph_and_wrong_script_raise(self):
        with self.assertRaises(KeyError):
            glyph_rows_axes("€")
        with self.assertRaises(KeyError):
            glyph_rows_axes("Ä", "latin")  # German extension only
        with self.assertRaises(KeyError):
            compose_segments([("latin", "Ä")])


class TestCompositionAndScale(unittest.TestCase):
    def test_mixed_language_one_grid(self):
        composed = compose_segments(
            [("arabic", "سلام"), ("german", "Grün"),
             ("digits", "42")], scale_x=1, scale_y=1)
        self.assertEqual([s.script for s in composed.segments],
                         ["arabic", "german", "digits"])
        bboxes = composed.segment_bboxes
        self.assertLess(bboxes[0][2], bboxes[1][0])
        self.assertLess(bboxes[1][2], bboxes[2][0])
        scripts_in_cells = {c.script for c in composed.cells.values()}
        self.assertEqual(scripts_in_cells,
                         {"arabic", "german", "digits"})
        # German umlaut dots are dot ink.
        self.assertTrue(any(c.ink == "o" and c.char == "ü"
                            for c in composed.cells.values()))

    def test_auto_segments_mixed_text(self):
        segs = auto_segments("يÄ42?")
        self.assertEqual([(s.script, s.text) for s in segs],
                         [("arabic", "ي"), ("german", "Ä"),
                          ("digits", "42"), ("punctuation", "?")])
        self.assertTrue(compose_text_axes("يÄ42?").cells)

    def test_arabic_rtl_inside_segment(self):
        composed = compose_segments([("arabic", "يب")])
        first_char_cells = [x for (x, _), c in composed.cells.items()
                            if c.char == "ي"]
        second_char_cells = [x for (x, _), c in composed.cells.items()
                             if c.char == "ب"]
        self.assertGreater(min(first_char_cells),
                           max(second_char_cells))

    def test_nonuniform_scale_widens_and_narrows(self):
        wide = compose_segments([("latin", "HI")],
                                scale_x=3, scale_y=1)
        tall = compose_segments([("latin", "HI")],
                                scale_x=1, scale_y=3)
        unit = compose_segments([("latin", "HI")])
        self.assertEqual(wide.width, unit.width * 3)
        self.assertEqual(wide.height, unit.height)
        self.assertEqual(tall.width, unit.width)
        self.assertEqual(tall.height, unit.height * 3)
        # Same ink pixels, scaled cell counts multiply by sx*sy.
        self.assertEqual(len(wide.cells), len(unit.cells) * 3)
        self.assertEqual(len(tall.cells), len(unit.cells) * 3)

    def test_column_layout(self):
        composed = compose_segments(
            [("latin", "AB"), ("digits", "12")], layout="column")
        self.assertLess(composed.segment_bboxes[0][3],
                        composed.segment_bboxes[1][1])
        with self.assertRaises(ValueError):
            compose_segments([("latin", "AB")], layout="diagonal")

    def test_forced_exact_grid_and_never_clips(self):
        spec = AxesSpec(segments=[("latin", "HI")],
                        alphabet=one_symbol("+"),
                        scale_x=2, scale_y=1, width=60, height=20)
        task = build(spec)
        self.assertEqual((task.task.width, task.task.height), (60, 20))
        too_small = AxesSpec(segments=[("latin", "HELLO")],
                             alphabet=one_symbol("+"),
                             scale_x=3, scale_y=3, width=10, height=10)
        with self.assertRaises(ValueError):
            build(too_small, certify=False)


class TestAlphabetAxis(unittest.TestCase):
    def test_validation(self):
        with self.assertRaises(ValueError):
            one_symbol(".")               # empty marker
        with self.assertRaises(ValueError):
            two_symbol("+", "+")          # not distinct
        with self.assertRaises(ValueError):
            two_symbol("+", "-", "bogus")
        with self.assertRaises(ValueError):
            symbol_letter("+", "+")       # letter == symbol
        with self.assertRaises(ValueError):
            symbol_letter("+", "7")       # not a letter
        with self.assertRaises(ValueError):
            Alphabet("bogus", ("+",))

    def test_one_symbol_arbitrary(self):
        for sym in "+_=#@~":
            task = build(AxesSpec(segments=[("digits", "42")],
                                  alphabet=one_symbol(sym)),
                         certify=False)
            filled = {ch for row in task.plain_ideal_rows
                      for ch in row if ch != "."}
            self.assertEqual(filled, {sym})

    def test_two_symbol_body_dot(self):
        task = build(AxesSpec(segments=[("arabic", "ي")],
                              alphabet=two_symbol("=", "-")),
                     certify=False)
        rows = task.plain_ideal_rows
        self.assertTrue(any("=" in r for r in rows))
        dot_rows = [r for r in rows if "-" in r]
        self.assertEqual(len(dot_rows), 1)
        self.assertEqual(dot_rows[0].count("-"), 2)

    def test_two_symbol_checker(self):
        task = build(AxesSpec(
            segments=[("latin", "HI")],
            alphabet=two_symbol("+", "#", "checker")), certify=False)
        for y, row in enumerate(task.plain_ideal_rows):
            for x, ch in enumerate(row):
                if ch != ".":
                    self.assertEqual(ch, "+" if (x + y) % 2 == 0
                                     else "#")

    def test_two_symbol_fg_bg(self):
        task = build(AxesSpec(
            segments=[("latin", "HI")],
            alphabet=two_symbol("@", "~", "fg_bg")), certify=False)
        chars = {ch for row in task.plain_ideal_rows for ch in row}
        self.assertEqual(chars, {"@", "~"})   # no '.' anywhere
        result = task.verify_axes_answer(
            "\n".join(task.plain_ideal_rows))
        self.assertEqual(result.verdict, 1.0)

    def test_symbol_letter_rules(self):
        for rule in ("parity", "row", "column", "sequential"):
            task = build(AxesSpec(
                segments=[("latin", "CODE")],
                alphabet=symbol_letter("+", "K", rule)),
                certify=False)
            filled = [(x, y, ch)
                      for y, row in enumerate(task.plain_ideal_rows)
                      for x, ch in enumerate(row) if ch != "."]
            self.assertEqual({ch for _, _, ch in filled}, {"+", "K"})
            if rule == "parity":
                self.assertTrue(all(
                    ch == ("+" if (x + y) % 2 == 0 else "K")
                    for x, y, ch in filled))
            if rule == "sequential":
                seq = [ch for _, _, ch in filled]  # row-major
                self.assertTrue(all(
                    ch == ("+" if i % 2 == 0 else "K")
                    for i, ch in enumerate(seq)))


class TestRelationCheckers(unittest.TestCase):
    def test_between_columns_true_false(self):
        rows = ("+##-", "+.#-")
        self.assertTrue(check_between_columns(rows, (1, 0, 2, 1),
                                              "+", "-"))
        self.assertFalse(check_between_columns(
            ("+##-", "..#-"), (1, 0, 2, 1), "+", "-"))
        self.assertFalse(check_between_columns(rows, (0, 0, 2, 1),
                                               "+", "-"))  # no room

    def test_between_rows_true_false(self):
        rows = ("+++", "#.#", "---")
        self.assertTrue(check_between_rows(rows, (0, 1, 2, 1),
                                           "+", "-"))
        self.assertFalse(check_between_rows(
            ("++.", "#.#", "---"), (0, 1, 2, 1), "+", "-"))

    def test_letter_beside_symbol_true_false(self):
        self.assertTrue(check_letter_beside_symbol(
            ("A#..", "...."), "A", "#"))
        self.assertTrue(check_letter_beside_symbol(
            ("A...", "#..."), "A", "#"))
        # Diagonal does not count as beside.
        self.assertFalse(check_letter_beside_symbol(
            ("A...", ".#.."), "A", "#"))
        self.assertFalse(check_letter_beside_symbol(
            ("A...", "..#."), "A", "#"))

    def test_parts_touching_detail(self):
        rows = ("##..", "##..")
        detail = parts_touching_detail(rows, (0, 0, 1, 1),
                                       (2, 0, 3, 1))
        self.assertTrue(detail["bbox_adjacent"])
        self.assertFalse(detail["ink_adjacent"])  # B block empty
        self.assertTrue(check_parts_touching(rows, (0, 0, 1, 1),
                                             (2, 0, 3, 1)))
        rows = ("###.", "....")
        detail = parts_touching_detail(rows, (0, 0, 1, 0),
                                       (2, 0, 2, 0))
        self.assertTrue(detail["ink_adjacent"])
        # A gap column: not touching.
        self.assertFalse(check_parts_touching(
            ("##.#",), (0, 0, 1, 0), (3, 0, 3, 0)))

    def test_inside_frame_true_false(self):
        rows = ("~~~~~", "~...~", "~.#.~", "~...~", "~~~~~")
        self.assertTrue(check_inside_frame(rows, (2, 2, 2, 2),
                                           "~", gap=1))
        broken = ("~~.~~",) + rows[1:]
        self.assertFalse(check_inside_frame(broken, (2, 2, 2, 2),
                                            "~", gap=1))
        self.assertFalse(check_inside_frame(rows, (2, 2, 2, 2),
                                            "~", gap=2))


class TestBuiltRelationTasks(unittest.TestCase):
    def _check_ideal_and_mutation(self, task, mutate):
        self.assertTrue(all(task.check_relations(
            task.plain_ideal_rows)))
        rows = [list(r) for r in task.plain_ideal_rows]
        mutate(rows)
        mutated = tuple("".join(r) for r in rows)
        self.assertFalse(all(task.check_relations(mutated)))
        result = task.verify_axes_answer("\n".join(mutated))
        self.assertEqual(result.verdict, 0.0)
        self.assertFalse(result.diagnostics[
            "all_relations_satisfied"])

    def test_between_columns_task(self):
        task = build(AxesSpec(
            segments=[("german", "Öl")], alphabet=one_symbol("+"),
            relations=(between_columns("#", "@"),)))
        self.assertIn("between two symbols that touch it",
                      task.prompt)
        x0, y0, _, _ = task.answer_bbox
        self._check_ideal_and_mutation(
            task, lambda rows: rows[y0].__setitem__(x0 - 1, "."))

    def test_between_rows_task(self):
        task = build(AxesSpec(
            segments=[("digits", "42")], alphabet=one_symbol("+"),
            relations=(between_rows("#", "@"),)))
        _, y0, _, _ = task.answer_bbox
        self._check_ideal_and_mutation(
            task, lambda rows: rows[y0 - 1].__setitem__(0 + 2, "."))

    def test_letter_beside_symbol_task(self):
        task = build(AxesSpec(
            segments=[("latin", "HI")], alphabet=one_symbol("+"),
            relations=(letter_beside_symbol("Q", "#"),)))
        self.assertIn("sits beside the symbol", task.prompt)
        # Erase the beside letter (unique 'Q' in the grid).
        def erase(rows):
            for y, row in enumerate(rows):
                for x, ch in enumerate(row):
                    if ch == "Q":
                        rows[y][x] = "."
        self._check_ideal_and_mutation(task, erase)

    def test_parts_touching_task(self):
        task = build(AxesSpec(
            segments=[("arabic", "نور"), ("digits", "42")],
            alphabet=one_symbol("+"),
            relations=(parts_touching(0, 1),)))
        self.assertIn("touch", task.prompt)
        a, b = task.segment_bboxes
        self.assertEqual(a[2] + 1, b[0])  # meet, no gap column
        with self.assertRaises(ValueError):
            build(AxesSpec(
                segments=[("latin", "HI")], alphabet=one_symbol("+"),
                relations=(parts_touching(0, 1),)), certify=False)
        with self.assertRaises(ValueError):
            build(AxesSpec(
                segments=[("latin", "HI"), ("digits", "42")],
                alphabet=one_symbol("+"), segment_gap_cells=3,
                relations=(parts_touching(0, 1),)), certify=False)

    def test_inside_frame_task(self):
        task = build(AxesSpec(
            segments=[("latin", "HI")], alphabet=one_symbol("+"),
            relations=(inside_frame("~", gap=1),)))
        self.assertIn("inside a frame", task.prompt)
        fx0, fy0, _, _ = task.frame_bbox
        self._check_ideal_and_mutation(
            task, lambda rows: rows[fy0].__setitem__(fx0, "."))

    def test_relation_symbol_collision_rejected(self):
        with self.assertRaises(ValueError):
            build(AxesSpec(
                segments=[("latin", "HI")], alphabet=one_symbol("+"),
                relations=(between_columns("+", "#"),)),
                certify=False)
        with self.assertRaises(ValueError):
            build(AxesSpec(
                segments=[("latin", "HI")],
                alphabet=symbol_letter("+", "Q"),
                relations=(letter_beside_symbol("Q", "#"),)),
                certify=False)


class TestCombinationsAndScoring(unittest.TestCase):
    def test_full_combination_certified(self):
        spec = AxesSpec(
            segments=[("arabic", "سلام"), ("german", "Grün"),
                      ("digits", "42")],
            alphabet=two_symbol("=", "-", "body_dot"),
            scale_x=2, scale_y=1, layout="row",
            relations=(between_columns("+", "#"),
                       inside_frame("~", gap=1)))
        task = build(spec, seed=99)
        self.assertTrue(task.task.unique)
        self.assertIn("propagation", task.task.uniqueness_method)
        bad = [r for r in check_rules(task.task.rules, task.ideal)
               if not r.satisfied]
        self.assertEqual(bad, [])
        result = task.verify_axes_answer(
            "\n".join(task.plain_ideal_rows))
        self.assertEqual(result.verdict, 1.0)
        self.assertEqual(result.relation_results, (True, True))
        self.assertEqual(result.diagnostics["content_score"], 1.0)
        self.assertEqual(result.diagnostics["segment_scores"],
                         [1.0, 1.0, 1.0])
        self.assertEqual(result.diagnostics["scripts"],
                         ["arabic", "german", "digits"])
        # No ideal row leaks into the prompt.
        for row in task.plain_ideal_rows:
            if row.strip("."):
                self.assertNotIn(row, task.prompt)

    def test_imperfect_answer_diagnostics(self):
        task = build(AxesSpec(
            segments=[("latin", "CODE"), ("digits", "42")],
            alphabet=one_symbol("+"),
            relations=(inside_frame("~"),)), seed=3)
        rows = [list(r) for r in task.plain_ideal_rows]
        erased = 0
        for y, row in enumerate(rows):
            for x, ch in enumerate(row):
                if ch == "+" and erased < 6:
                    rows[y][x] = "."
                    erased += 1
        result = task.verify_axes_answer(
            "\n".join("".join(r) for r in rows))
        self.assertEqual(result.verdict, 0.0)
        self.assertLess(result.diagnostics["content_score"], 1.0)
        self.assertGreater(result.diagnostics["content_score"], 0.8)
        # Frame relation still holds; content is what failed.
        self.assertEqual(result.relation_results, (True,))

    def test_form_issue_disallowed_symbol(self):
        task = build(AxesSpec(segments=[("latin", "HI")],
                              alphabet=one_symbol("+")), certify=False)
        rows = [list(r) for r in task.plain_ideal_rows]
        rows[0][0] = "€"
        result = task.verify_axes_answer(
            "\n".join("".join(r) for r in rows))
        self.assertEqual(result.verdict, 0.0)
        self.assertTrue(result.form_issues)


class TestSeedGeneratorAndParameterSpace(unittest.TestCase):
    def test_deterministic_per_seed(self):
        a = generate_axes_task(123, certify=False)
        b = generate_axes_task(123, certify=False)
        self.assertEqual(a.prompt, b.prompt)
        self.assertEqual(a.ideal, b.ideal)
        self.assertEqual(axis_summary(a), axis_summary(b))
        c = generate_axes_task(124, certify=False)
        self.assertNotEqual(a.prompt, c.prompt)

    def test_generated_tasks_certified_and_self_consistent(self):
        for seed in range(12):
            task = generate_axes_task(seed)
            self.assertTrue(task.task.unique, seed)
            result = task.verify_axes_answer(
                "\n".join(task.plain_ideal_rows))
            self.assertEqual(result.verdict, 1.0, seed)
            self.assertTrue(all(result.relation_results), seed)

    def test_axis_coverage_over_seeds(self):
        kinds, layouts, scripts, relations = set(), set(), set(), set()
        scales = set()
        for seed in range(80):
            summary = axis_summary(generate_axes_task(
                seed, certify=False))
            kinds.add(summary["alphabet_kind"])
            layouts.add(summary["layout"])
            scripts.update(summary["scripts"])
            relations.update(summary["relations"])
            scales.add((summary["scale_x"], summary["scale_y"]))
        self.assertEqual(kinds, {"one_symbol", "two_symbol",
                                 "symbol_letter"})
        self.assertEqual(layouts, {"row", "column"})
        self.assertTrue({"arabic", "latin", "german", "digits",
                         "punctuation"} <= scripts)
        self.assertTrue({"between_columns", "between_rows",
                         "inside_frame", "letter_beside_symbol",
                         "parts_touching"} <= relations)
        self.assertTrue(any(sx != sy for sx, sy in scales))

    def test_parameter_space_product(self):
        space = parameter_space_size()
        b = space["breakdown"]
        nominal = (b["content_options"] * b["alphabet_options"]
                   * b["scale_options"] * b["layout_options"]
                   * b["relation_options_nominal"]
                   * b["color_options"])
        self.assertEqual(space["nominal_total"], nominal)
        lower = (b["content_options_multi_part"]
                 * b["alphabet_options"] * b["scale_options"]
                 * b["layout_options"] * b["relation_options_lower"]
                 * b["color_options"])
        self.assertEqual(space["lower_bound_total"], lower)
        self.assertLess(lower, nominal)
        self.assertGreater(lower, 10 ** 12)
        # Every axis genuinely multiplies: each factor >= 2.
        for key in ("content_options", "alphabet_options",
                    "scale_options", "layout_options",
                    "relation_options_lower", "color_options"):
            self.assertGreaterEqual(b[key], 2, key)

    def test_distinctness_battery_200_seeds(self):
        result = distinctness_battery(200)
        self.assertEqual(result["n_seeds"], 200)
        self.assertEqual(result["distinct_prompts"], 200)
        self.assertEqual(result["distinct_ideals"], 200)
        self.assertEqual(result["distinct_axis_points"], 200)


if __name__ == "__main__":
    unittest.main()
