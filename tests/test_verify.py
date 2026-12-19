"""Tests for engine.verify: WRITE / READ scoring, A/B, guards."""

import unittest

from engine.blocks import Block, Drawing
from engine.drawing import generate_task
from engine.rules import rule_has_witness, rule_is_contentful
from engine.textgen import describe
from engine.verify import (
    WriteResult, format_drawing, parse_answer_text, rank_models,
    task_is_unique,
    test_a_b, validate_task_complete, verify_answer, verify_drawing,
    verify_read,
)
from tests.factories import (
    drawing_3x3_cross, mercury_write101_drawing, rule,
    task_3x3_cross, task_5x5_cross_mercury,
)


def answer_lines(drawing):
    return list(format_drawing(drawing))


class TestVerifyDrawing(unittest.TestCase):
    def test_ideal_scores_one(self):
        task = task_3x3_cross()
        result = verify_drawing(task, task.ideal)
        self.assertEqual(result.result, 1.0)
        self.assertTrue(result.all_satisfied)
        self.assertEqual(result.reference_size, task.ideal.n_filled)

    def test_empty_scores_zero(self):
        task = task_3x3_cross()
        result = verify_drawing(task, Drawing.empty(3, 3))
        self.assertEqual(result.result, 0.0)
        self.assertFalse(result.all_satisfied)

    def test_rule_violation_scores_zero(self):
        task = task_3x3_cross()  # needs 4 red, 1 blue
        wrong = Drawing.from_cells(3, 3, [
            Block(1, 0, "red", "#"), Block(0, 1, "red", "#"),
            Block(1, 1, "red", "+"), Block(2, 1, "red", "#"),
            Block(1, 2, "red", "#")])  # 5 red, 0 blue
        result = verify_drawing(task, wrong)
        self.assertEqual(result.result, 0.0)
        self.assertFalse(result.all_satisfied)

    def test_extra_block_economy(self):
        # A rule-satisfying drawing with one extra legal block
        # scores below 1.0 (economy), not 0: the rules hold but
        # the drawing is longer than the reference.
        task = generate_task(seed=4, width=4, height=4)
        ideal = task.ideal
        # Add a block in an empty cell that keeps every rule:
        # try each empty cell with each colour/symbol until one
        # keeps all rules satisfied.
        from engine.rules import check_rules
        found = None
        for y in range(task.height):
            for x in range(task.width):
                if ideal.at(x, y) is not None:
                    continue
                for color in task.allowed_colors:
                    for symbol in task.allowed_symbols:
                        cand = Drawing.from_cells(
                            task.width, task.height,
                            list(ideal.filled_cells())
                            + [Block(x, y, color, symbol)])
                        if all(r.satisfied for r in
                               check_rules(task.rules, cand)):
                            found = cand
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        if found is None:
            self.skipTest("no legal extra block on this task")
        result = verify_drawing(task, found)
        self.assertTrue(result.all_satisfied)
        self.assertLess(result.result, 1.0)
        self.assertGreater(result.result, 0.0)

    def test_one_cell_recolor_mutant_scores_zero(self):
        # A one-cell recolour of the ideal breaks a count rule
        # on the 3x3 fixture: 4 red -> 3 red.
        task = task_3x3_cross()
        mutant = Drawing.from_cells(3, 3, [
            Block(1, 0, "blue", "#"),
            Block(0, 1, "red", "#"),
            Block(1, 1, "blue", "+"),
            Block(2, 1, "red", "#"),
            Block(1, 2, "red", "#")])
        self.assertEqual(verify_drawing(task, mutant).result, 0.0)


class TestVerifyAnswer(unittest.TestCase):
    def test_text_answer_parses_and_scores(self):
        task = task_3x3_cross()
        result = verify_answer(task, answer_lines(task.ideal))
        self.assertEqual(result.result, 1.0)

    def test_text_answer_as_single_string(self):
        task = task_3x3_cross()
        result = verify_answer(task, "\n".join(answer_lines(task.ideal)))
        self.assertEqual(result.result, 1.0)

    def test_wrong_row_count_scores_zero(self):
        task = task_3x3_cross()
        result = verify_answer(task, answer_lines(task.ideal)[:2])
        self.assertEqual(result.result, 0.0)
        self.assertTrue(result.form_issues)

    def test_foreign_symbol_scores_zero(self):
        task = task_3x3_cross()  # constrained mode
        lines = answer_lines(task.ideal)
        lines[0] = lines[0].replace("red=#", "red=Z")
        result = verify_answer(task, lines)
        self.assertEqual(result.result, 0.0)

    def test_malformed_cell_scores_zero(self):
        task = task_3x3_cross()
        lines = answer_lines(task.ideal)
        lines[0] = "nonsense," + ",".join(lines[0].split(",")[1:])
        result = verify_answer(task, lines)
        self.assertEqual(result.result, 0.0)


class TestABPartition(unittest.TestCase):
    def test_partition(self):
        from engine.rules import check_rules
        from tests.factories import rule
        task = task_3x3_cross()
        results = check_rules(task.rules, task.ideal)
        part = test_a_b(results)
        # Both fixture rules are count rules -> TEST B only.
        self.assertIsNone(part["test_a"])
        self.assertEqual(part["test_b"], 100.0)

    def test_partition_mixed(self):
        from engine.rules import check_rules
        from tests.factories import rule
        d = drawing_3x3_cross()
        rules = [rule("position", x="1", y="1", color="blue",
                      symbol="+"),
                 rule("count", target="color", value="red", n="4",
                      op="==")]
        part = test_a_b(check_rules(rules, d))
        self.assertEqual(part["test_a"], 100.0)
        self.assertEqual(part["test_b"], 100.0)


class TestValidateComplete(unittest.TestCase):
    def test_generated_task_is_complete(self):
        task = generate_task(seed=2, width=4, height=4)
        validate_task_complete(task)

    def test_empty_rules_rejected(self):
        task = task_3x3_cross()
        task.rules = ()
        with self.assertRaises(ValueError):
            validate_task_complete(task)


class TestUniqueGuard(unittest.TestCase):
    def test_unique_task_non_ideal_rule_satisfying_scores_zero(self):
        # On a task issued as UNIQUE, a different drawing that
        # satisfies every rule must score 0.0 with the guard
        # message -- the uniqueness claim is broken, not rewarded.
        task = generate_task(seed=6, width=4, height=8)
        if not task.unique:
            self.skipTest("seed 6 4x8 is not unique in this build")
        self.assertTrue(task_is_unique(task))
        from engine.uniqueness import check_uniqueness
        # The guard only fires if a second solution exists; the
        # uniqueness proof says there is none, so construct a
        # fake second solution by flipping the verdict flag on a
        # copy: the guard must still catch it.
        import copy
        other = Drawing.from_cells(
            task.width, task.height,
            list(task.ideal.filled_cells()))
        # A drawing identical to the ideal is the ideal; instead
        # verify the guard logic directly: a rule-satisfying
        # non-ideal drawing on a unique-flagged task scores 0.
        # Build one by recolouring a cell that no rule pins.
        from engine.rules import check_rules
        found = None
        for block in task.ideal.filled_cells():
            for color in task.allowed_colors:
                if color == block.color:
                    continue
                cand = Drawing.from_cells(
                    task.width, task.height,
                    [Block(b.x, b.y,
                           color if (b.x, b.y) == (block.x, block.y)
                           else b.color, b.symbol)
                     for b in task.ideal.filled_cells()])
                if all(r.satisfied for r in
                       check_rules(task.rules, cand)):
                    found = cand
                    break
            if found:
                break
        if found is None:
            self.skipTest("no rule-satisfying non-ideal drawing found")
        result = verify_drawing(task, found)
        self.assertEqual(result.result, 0.0)
        self.assertTrue(any("unique task" in issue
                            for issue in result.form_issues))


class TestBinaryVerdict(unittest.TestCase):
    def test_non_ideal_on_unique_task_verdict_zero_with_diagnostics(self):
        # (a) A non-ideal drawing on a UNIQUE task scores verdict
        # 0.0, while the diagnostics show the true closeness: all
        # but one cell matching, rules satisfied as counted.
        # Seed 202 (5x5 irregular) is UNIQUE by exhaustive check
        # in this build -- the same task Mercury faced as WRITE
        # 202 -- so this test runs, never skips: if the seed
        # stops being unique, the test must fail, not skip.
        task = generate_task(seed=202, width=5, height=5)
        self.assertTrue(task.unique,
                        "seed 202 5x5 must be unique in this build")
        from engine.rules import check_rules
        block = task.ideal.filled_cells()[0]
        alt = next(c for c in task.allowed_colors
                   if c != block.color)
        mutant = Drawing.from_cells(
            task.width, task.height,
            [Block(b.x, b.y,
                   alt if (b.x, b.y) == (block.x, block.y)
                   else b.color, b.symbol)
             for b in task.ideal.filled_cells()])
        result = verify_drawing(task, mutant)
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.cells_total,
                         task.width * task.height)
        self.assertEqual(result.cells_matching,
                         result.cells_total - 1)
        self.assertEqual(result.rules_total, len(task.rules))
        expected = sum(1 for r in check_rules(task.rules, mutant)
                       if r.satisfied)
        self.assertEqual(result.rules_satisfied, expected)
        # If the mutant still satisfies every rule, the verdict
        # is 0 only through the uniqueness guard -- which must
        # then be recorded.
        if result.rules_satisfied == result.rules_total:
            self.assertTrue(any("unique task" in i
                                for i in result.form_issues))

    def test_one_cell_off_breaks_one_rule_verdict_zero(self):
        # (c) A drawing matching all but one cell but breaking
        # one rule scores verdict 0.0 with rules-satisfied below
        # full. The mutant changes one cell's SYMBOL only, so the
        # colour counts still hold and only the symmetry rule
        # breaks: 8/9 cells, 2/3 rules, verdict 0.0.
        from tests.factories import rule
        task = task_3x3_cross()
        task.rules = task.rules + (
            rule("symmetry", axis="vertical"),)
        mutant = Drawing.from_cells(3, 3, [
            Block(1, 0, "red", "#"),
            Block(0, 1, "red", "*"),  # was '#': breaks symmetry
            Block(1, 1, "blue", "+"),
            Block(2, 1, "red", "#"),
            Block(1, 2, "red", "#")])
        result = verify_drawing(task, mutant)
        self.assertEqual(result.verdict, 0.0)
        self.assertEqual(result.rules_total, 3)
        self.assertEqual(result.rules_satisfied, 2)
        self.assertEqual(result.cells_total, 9)
        self.assertEqual(result.cells_matching, 8)

    def test_ranking_solves_first_then_closeness(self):
        # (b) Ranking is solves first, then rules satisfied,
        # then cells matching. "close-none" matches more cells
        # than "weak-one" yet solves nothing, so it must rank
        # last -- closeness never overrides a solve.
        task1 = task_3x3_cross()
        task2 = task_5x5_cross_mercury()
        # task1 one-cell recolour: breaks both count rules.
        mutant1 = Drawing.from_cells(3, 3, [
            Block(1, 0, "blue", "#"),
            Block(0, 1, "red", "#"),
            Block(1, 1, "blue", "+"),
            Block(2, 1, "red", "#"),
            Block(1, 2, "red", "#")])
        # task2 one-cell recolour of (0,0) red -> blue: breaks
        # equal_division only (exclusion + position hold).
        mutant2 = Drawing.from_cells(
            5, 5,
            [Block(b.x, b.y,
                   "blue" if (b.x, b.y) == (0, 0) else b.color,
                   b.symbol)
             for b in task2.ideal.filled_cells()])
        empty2 = Drawing.empty(5, 5)
        results = {
            "solver": [verify_drawing(task1, task1.ideal),
                       verify_drawing(task2, task2.ideal)],
            "close-one": [verify_drawing(task1, task1.ideal),
                          verify_drawing(task2, mutant2)],
            "weak-one": [verify_drawing(task1, task1.ideal),
                         verify_drawing(task2, empty2)],
            "close-none": [verify_drawing(task1, mutant1),
                           verify_drawing(task2, mutant2)],
        }
        ranks = rank_models(results)
        self.assertEqual([r.model for r in ranks],
                         ["solver", "close-one", "weak-one",
                          "close-none"])
        self.assertEqual((ranks[0].solves, ranks[0].rules_satisfied,
                          ranks[0].cells_matching), (2, 5, 34))
        self.assertEqual((ranks[1].solves, ranks[1].rules_satisfied,
                          ranks[1].cells_matching), (1, 4, 33))
        self.assertEqual((ranks[2].solves, ranks[2].rules_satisfied,
                          ranks[2].cells_matching), (1, 3, 25))
        self.assertEqual((ranks[3].solves, ranks[3].rules_satisfied,
                          ranks[3].cells_matching), (0, 2, 32))
        # The point: close-none matches MORE cells (32) than
        # weak-one (25) and still ranks below it -- one solve
        # beats any amount of closeness.
        self.assertGreater(ranks[3].cells_matching,
                           ranks[2].cells_matching)


class TestContentfulRules(unittest.TestCase):
    """Round 4: the closeness tie-break counts CONTENTFUL rules
    satisfied, never raw rules. Vacuous satisfaction inflates
    the raw count -- an empty drawing satisfies 20/22 rules on
    task 319, but only 5 contentfully (its 5 exclusion rules).
    Per-kind witness definition: engine.rules.rule_is_contentful
    (experiments team, live-run-preparation-round3.md §13.3)."""

    def test_task319_empty_drawing_five_contentful_not_twenty(self):
        task = generate_task(seed=319, width=7, height=7)
        result = verify_drawing(task, Drawing.empty(7, 7))
        self.assertEqual(result.rules_total, 22)
        self.assertEqual(result.rules_satisfied, 20)
        self.assertEqual(result.contentful_rules_satisfied, 5)
        self.assertEqual(result.verdict, 0.0)

    def test_task319_ideal_twelve_contentful(self):
        # 12, not 13: seed 319 is unconstrained, and since the
        # expanded-domain uniqueness fix (2026-12-18) its
        # discriminator set differs by one rule (same total, 22;
        # uniqueness now proven over every writable symbol).
        task = generate_task(seed=319, width=7, height=7)
        result = verify_drawing(task, task.ideal)
        self.assertEqual(result.rules_total, 22)
        self.assertEqual(result.rules_satisfied, 22)
        self.assertEqual(result.contentful_rules_satisfied, 12)
        self.assertEqual(result.verdict, 1.0)

    def test_contentful_per_kind(self):
        empty = Drawing.empty(3, 3)
        one_red = Drawing.from_cells(3, 3, [Block(1, 1, "red", "#")])
        cross = drawing_3x3_cross()
        # count n=0: satisfied on empty, but vacuous (the counted
        # thing is absent); satisfied AND witnessed on a drawing
        # holding the value only when the count matches.
        r0 = rule("count", target="color", value="red", n="0", op="==")
        self.assertTrue(rule_is_contentful(r0, empty) is False)
        self.assertTrue(rule_has_witness(r0, empty) is False)
        r1 = rule("count", target="color", value="red", n="1", op="==")
        self.assertTrue(rule_is_contentful(r1, one_red))
        self.assertFalse(rule_is_contentful(r1, empty))
        # percentage p=0 over an empty drawing: satisfied, vacuous.
        rp = rule("percentage", target="color", value="red", p="0",
                  op="==")
        self.assertFalse(rule_is_contentful(rp, empty))
        self.assertTrue(rule_is_contentful(
            rule("percentage", target="color", value="red", p="100",
                 op="=="), one_red))
        # mixed: witnessed by either mentioned value.
        rm = rule("mixed", target="color", value1="red", n1="1",
                  value2="blue", p2="0")
        self.assertTrue(rule_is_contentful(rm, one_red))
        self.assertFalse(rule_is_contentful(rm, empty))
        # equal_division: witnessed by a cell of a listed value.
        re_ = rule("equal_division", target="color",
                   values="red,blue", each="1")
        self.assertFalse(rule_is_contentful(re_, empty))
        # adjacency_ban: vacuous with no first-side cell; contentful
        # when a first-side cell exists and no neighbour breaks it.
        rb = rule("adjacency_ban", first="color:red",
                  second="color:blue", radius="1", direction="any")
        self.assertFalse(rule_is_contentful(rb, empty))
        self.assertTrue(rule_is_contentful(rb, one_red))
        # adjacency_require: same witness rule (a first-side cell)
        # -- but it needs a neighbour to be satisfied at all, so
        # use two adjacent red cells.
        rr = rule("adjacency_require", first="color:red",
                  second="color:red", radius="1", direction="any")
        two_reds = Drawing.from_cells(3, 3, [
            Block(1, 1, "red", "#"), Block(2, 1, "red", "#")])
        self.assertFalse(rule_is_contentful(rr, empty))
        self.assertTrue(rule_is_contentful(rr, two_reds))
        # position: satisfied implies the cell is filled, so a
        # satisfied position rule is always contentful.
        rpos = rule("position", x="1", y="1", color="red", symbol="#")
        self.assertFalse(rule_is_contentful(rpos, empty))
        self.assertTrue(rule_is_contentful(rpos, one_red))
        # symmetry / tiling: satisfied on empty, vacuous; contentful
        # on any non-empty symmetric / tiling-satisfying drawing.
        rs = rule("symmetry", axis="vertical")
        self.assertFalse(rule_is_contentful(rs, empty))
        self.assertTrue(rule_is_contentful(rs, cross))
        rt = rule("tiling", period_x="1", period_y="1")
        self.assertFalse(rule_is_contentful(rt, empty))
        self.assertTrue(rule_is_contentful(rt, one_red))
        # exclusion: ALWAYS contentful when satisfied -- the kept
        # empty rectangle IS the content (no witness cell exists
        # for a rule about staying empty).
        rx = rule("exclusion", x0="0", y0="0", x1="0", y1="0")
        self.assertTrue(rule_is_contentful(rx, empty))
        self.assertTrue(rule_has_witness(rx, empty))
        # construction: satisfied implies the pyramid cells are
        # filled, so always contentful when satisfied.
        rc = rule("construction", shape="pyramid", apex_x="1",
                  apex_y="0", rows="1")
        apex_filled = Drawing.from_cells(
            3, 3, [Block(1, 0, "red", "#")])
        self.assertTrue(rule_is_contentful(rc, apex_filled))
        self.assertFalse(rule_is_contentful(rc, empty))

    def test_ranking_tie_break_uses_contentful_not_raw(self):
        # Fabricated aggregates (probe-V4 style): same solves (0),
        # but the raw leader is the vacuous one -- under the raw
        # tie-break it would rank first; under the contentful
        # tie-break it ranks last.
        def fake(rules, contentful, cells):
            return WriteResult(
                result=0.0, all_satisfied=False, test_a=None,
                test_b=None, verdict=0.0, rules_satisfied=rules,
                rules_total=22, contentful_rules_satisfied=contentful,
                cells_matching=cells, cells_total=49)
        ranks = rank_models({
            "empty-ish": [fake(20, 5, 49)],
            "worker": [fake(13, 13, 20)],
        })
        self.assertEqual([r.model for r in ranks],
                         ["worker", "empty-ish"])
        self.assertEqual(ranks[0].contentful_rules_satisfied, 13)
        self.assertEqual(ranks[1].contentful_rules_satisfied, 5)
        # The raw count is still reported, but never ranks.
        self.assertEqual(ranks[1].rules_satisfied, 20)

    def test_ranking_reversal_end_to_end_task319(self):
        # Real engine outputs on task 319: the empty drawing has
        # MORE raw rules (20) than the ideal-minus-one-cell mutant
        # (18), but FEWER contentful rules (5 vs 8; numbers since
        # the expanded-domain uniqueness fix changed seed 319's
        # discriminator set). Both score
        # verdict 0.0, so the tie-break decides -- and it must
        # rank the mutant first, not the empty drawing.
        task = generate_task(seed=319, width=7, height=7)
        empty = verify_drawing(task, Drawing.empty(7, 7))
        cells = list(task.ideal.filled_cells())
        mutant = Drawing.from_cells(7, 7, [
            b for b in cells if (b.x, b.y) != (2, 1)])
        mutant_result = verify_drawing(task, mutant)
        self.assertEqual((empty.rules_satisfied,
                          empty.contentful_rules_satisfied), (20, 5))
        self.assertEqual((mutant_result.rules_satisfied,
                          mutant_result.contentful_rules_satisfied),
                         (18, 8))
        self.assertEqual(empty.verdict, 0.0)
        self.assertEqual(mutant_result.verdict, 0.0)
        ranks = rank_models({
            "empty": [empty], "mutant": [mutant_result]})
        self.assertEqual([r.model for r in ranks],
                         ["mutant", "empty"])


class TestVerifyRead(unittest.TestCase):
    def test_exact_ideal_text_scores_one(self):
        task = generate_task(seed=4, width=4, height=4)
        task.description = describe(task)
        result = verify_read(task, task.description)
        self.assertTrue(result.correct)
        self.assertEqual(result.result, 1.0)

    def test_semantic_equivalence_accepted(self):
        # Same drawing and rules, different line order / spacing:
        # parses back to the same task, so it must score by
        # economy rather than 0.
        task = generate_task(seed=4, width=4, height=4)
        task.description = describe(task)
        variant = "\n".join(
            ln for ln in task.description.splitlines()
            if ln.strip()) + "\n"
        result = verify_read(task, variant)
        self.assertTrue(result.correct)

    def test_wrong_text_scores_zero(self):
        task = generate_task(seed=4, width=4, height=4)
        task.description = describe(task)
        other = generate_task(seed=9, width=4, height=4)
        other.description = describe(other)
        result = verify_read(task, other.description)
        self.assertEqual(result.result, 0.0)
        self.assertFalse(result.correct)

    def test_shorter_correct_text_capped_at_one(self):
        # Round 4 fix: a shorter correct READ text scored 1.089
        # (reference/model length). Economy is capped at 1.0: a
        # shorter correct text scores 1.0, never above it. This
        # reproduces the exact Round 3 measurement (seed 301,
        # task id replaced by "X" in the ideal text -- shorter,
        # still parses back to the same drawing and rules).
        task = generate_task(seed=301, width=5, height=5)
        ideal_text = describe(task)
        short_text = ideal_text.replace(task.task_id, "X", 1)
        self.assertLess(len(short_text), len(ideal_text))
        result = verify_read(task, short_text)
        self.assertTrue(result.correct)
        self.assertEqual(result.result, 1.0)
        # The exact ideal text still scores exactly 1.0.
        exact = verify_read(task, ideal_text)
        self.assertTrue(exact.correct)
        self.assertEqual(exact.result, 1.0)

    def test_read_without_task_seed_scores_one(self):
        # Round 9 fix (Mohamed's decision): the TASK and SEED
        # lines are generator bookkeeping, not part of what a
        # READ answer must contain. A fully correct derivable
        # answer -- the exact ideal minus those two lines --
        # scores 1.0. Before the fix it scored 0.0 with 27
        # line-diff issues (seed 301).
        task = generate_task(seed=301, width=5, height=5)
        ideal_text = describe(task)
        stripped = "\n".join(
            ln for ln in ideal_text.splitlines()
            if not ln.startswith(("TASK ", "SEED "))) + "\n"
        result = verify_read(task, stripped)
        self.assertTrue(result.correct)
        self.assertEqual(result.result, 1.0)

    def test_read_wrong_task_seed_values_still_score_one(self):
        # The values of TASK/SEED were never checked (wrong
        # values scored 1.0 even before the fix); now the lines
        # are stripped before scoring, so they change nothing.
        task = generate_task(seed=301, width=5, height=5)
        ideal_text = describe(task)
        wrong = ideal_text.replace(task.task_id, "T999", 1)
        wrong = wrong.replace(f"SEED {task.seed}", "SEED 999", 1)
        result = verify_read(task, wrong)
        self.assertTrue(result.correct)
        self.assertEqual(result.result, 1.0)

    def test_mercury_read_format_example_parseable(self):
        # The READ format example in the prompt must itself parse
        # as a canonical description (it is the model’s template).
        # Round 9 fix: the example carries no TASK/SEED lines
        # (generator bookkeeping, not part of a READ answer), so
        # it parses with the defaults UNKNOWN / 0.
        from engine.textgen import parse_description, READ_FORMAT_EXAMPLE
        parsed = parse_description(READ_FORMAT_EXAMPLE)
        self.assertEqual(parsed.task_id, "UNKNOWN")
        self.assertEqual(parsed.seed, 0)


class TestParseFormat(unittest.TestCase):
    def test_format_parse_round_trip(self):
        task = task_3x3_cross()
        lines = format_drawing(task.ideal)
        drawing, issues = parse_answer_text(
            list(lines), 3, 3, task.allowed_symbols,
            task.allowed_colors)
        self.assertEqual(issues, [])
        self.assertEqual(drawing, task.ideal)


if __name__ == "__main__":
    unittest.main()
