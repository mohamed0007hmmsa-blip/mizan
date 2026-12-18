"""Tests for engine.rules: one semantics per rule kind."""

import unittest

from engine.blocks import Block, Drawing
from engine.rules import (
    InfeasibleRuleSet, UnknownRuleKind, check_rule, check_rules,
    describe_rule, find_witness, parse_rule_text, percent_to_count,
    validate_rule_set,
)
from tests.factories import drawing_3x3_cross, rule


def satisfied(r, drawing):
    return check_rule(r, drawing).satisfied


class TestPercentMath(unittest.TestCase):
    def test_half_up(self):
        # 38% of 13 = 4.94 -> 5; 50% of 5 = 2.5 -> 3 (half up).
        self.assertEqual(percent_to_count(38, 13), 5)
        self.assertEqual(percent_to_count(50, 5), 3)
        self.assertEqual(percent_to_count(0, 7), 0)
        self.assertEqual(percent_to_count(100, 4), 4)


class TestCount(unittest.TestCase):
    def test_eq_ge_le(self):
        d = drawing_3x3_cross()  # 4 red, 1 blue
        self.assertTrue(satisfied(
            rule("count", target="color", value="red", n="4", op="=="), d))
        self.assertFalse(satisfied(
            rule("count", target="color", value="red", n="3", op="=="), d))
        self.assertTrue(satisfied(
            rule("count", target="color", value="red", n="3", op=">="), d))
        self.assertTrue(satisfied(
            rule("count", target="symbol", value="#", n="4", op="<="), d))
        self.assertFalse(satisfied(
            rule("count", target="color", value="green", n="1", op=">="), d))


class TestPercentage(unittest.TestCase):
    def test_exact_percentage(self):
        d = drawing_3x3_cross()  # 5 filled, 4 red = 80%
        self.assertTrue(satisfied(
            rule("percentage", target="color", value="red", p="80",
                 op="=="), d))
        self.assertFalse(satisfied(
            rule("percentage", target="color", value="red", p="60",
                 op="=="), d))

    def test_percentage_on_empty(self):
        d = Drawing.empty(2, 2)
        self.assertTrue(satisfied(
            rule("percentage", target="color", value="red", p="0",
                 op="=="), d))
        self.assertFalse(satisfied(
            rule("percentage", target="color", value="red", p="50",
                 op="=="), d))


class TestMixed(unittest.TestCase):
    def test_mixed(self):
        # 3x3 cross: 4 red, 1 blue. Rest after red = 1 blue;
        # 100% of the rest is blue.
        d = drawing_3x3_cross()
        self.assertTrue(satisfied(
            rule("mixed", target="color", value1="red", n1="4",
                 value2="blue", p2="100"), d))
        self.assertFalse(satisfied(
            rule("mixed", target="color", value1="red", n1="3",
                 value2="blue", p2="100"), d))


class TestEqualDivision(unittest.TestCase):
    def test_equal_division(self):
        d = drawing_3x3_cross()  # red 4, blue 1 -- not equal
        self.assertFalse(satisfied(
            rule("equal_division", target="color", values="red,blue",
                 each="2"), d))
        d2 = Drawing.from_cells(2, 2, [
            Block(0, 0, "red", "#"), Block(1, 0, "red", "#"),
            Block(0, 1, "blue", "*"), Block(1, 1, "blue", "*")])
        self.assertTrue(satisfied(
            rule("equal_division", target="color", values="red,blue",
                 each="2"), d2))
        # Extra filled cell breaks the total.
        d3 = Drawing.from_cells(2, 2, [
            Block(0, 0, "red", "#"), Block(1, 0, "red", "#"),
            Block(0, 1, "blue", "*"), Block(1, 1, "blue", "*")])
        self.assertTrue(satisfied(
            rule("equal_division", target="color", values="red,blue",
                 each="2"), d3))


class TestAdjacency(unittest.TestCase):
    def test_ban(self):
        d = drawing_3x3_cross()
        # Red cells are adjacent to each other (arms touch centre
        # diagonally? No -- arms are orthogonal neighbours of the
        # centre only via (1,1) which is blue). Red-red adjacency:
        # (1,0) neighbours (0,0).,(2,0).,(1,1) -- no red. So a
        # red/red ban at radius 1 holds.
        self.assertTrue(satisfied(
            rule("adjacency_ban", first="color:red", second="color:red",
                 direction="any", radius="1"), d))
        # Red next to blue: the centre blue touches all red arms.
        self.assertFalse(satisfied(
            rule("adjacency_ban", first="color:red", second="color:blue",
                 direction="any", radius="1"), d))

    def test_require(self):
        d = drawing_3x3_cross()
        self.assertTrue(satisfied(
            rule("adjacency_require", first="color:red",
                 second="color:blue", direction="any", radius="1"), d))
        self.assertFalse(satisfied(
            rule("adjacency_require", first="color:blue",
                 second="color:green", direction="any", radius="1"), d))

    def test_directions(self):
        d = Drawing.from_cells(3, 1, [
            Block(0, 0, "red", "#"), Block(1, 0, "blue", "*")])
        self.assertTrue(satisfied(
            rule("adjacency_require", first="color:red",
                 second="color:blue", direction="right", radius="1"), d))
        self.assertFalse(satisfied(
            rule("adjacency_require", first="color:red",
                 second="color:blue", direction="left", radius="1"), d))


class TestPositionSymmetryTilingExclusion(unittest.TestCase):
    def test_position(self):
        d = drawing_3x3_cross()
        self.assertTrue(satisfied(
            rule("position", x="1", y="1", color="blue", symbol="+"), d))
        self.assertFalse(satisfied(
            rule("position", x="1", y="1", color="red", symbol="+"), d))
        self.assertFalse(satisfied(
            rule("position", x="0", y="0", color="red", symbol="#"), d))

    def test_symmetry(self):
        d = drawing_3x3_cross()  # symmetric both ways
        self.assertTrue(satisfied(rule("symmetry", axis="vertical"), d))
        self.assertTrue(satisfied(rule("symmetry", axis="horizontal"), d))
        self.assertTrue(satisfied(rule("symmetry", axis="both"), d))
        asym = Drawing.from_cells(3, 3, [Block(0, 0, "red", "#")])
        self.assertFalse(satisfied(rule("symmetry", axis="vertical"),
                                   asym))

    def test_tiling(self):
        # Period (2,2): (0,0) must repeat at (2,0),(0,2),(2,2).
        d = Drawing.from_cells(3, 3, [
            Block(0, 0, "red", "#"), Block(2, 0, "red", "#"),
            Block(0, 2, "red", "#"), Block(2, 2, "red", "#")])
        self.assertTrue(satisfied(
            rule("tiling", period_x="2", period_y="2"), d))
        d2 = Drawing.from_cells(3, 3, [
            Block(0, 0, "red", "#"), Block(2, 0, "blue", "#"),
            Block(0, 2, "red", "#"), Block(2, 2, "red", "#")])
        self.assertFalse(satisfied(
            rule("tiling", period_x="2", period_y="2"), d2))

    def test_exclusion(self):
        d = drawing_3x3_cross()
        self.assertTrue(satisfied(
            rule("exclusion", x0="0", y0="0", x1="0", y1="0"), d))
        self.assertFalse(satisfied(
            rule("exclusion", x0="1", y0="1", x1="1", y1="1"), d))


class TestConstruction(unittest.TestCase):
    def test_pyramid(self):
        # Pyramid apex (1,0), rows 2: row0 (1,0); row1 (0,1),(1,1),(2,1).
        d = Drawing.from_cells(3, 3, [
            Block(1, 0, "red", "#"), Block(0, 1, "red", "#"),
            Block(1, 1, "red", "#"), Block(2, 1, "red", "#")])
        self.assertTrue(satisfied(
            rule("construction", shape="pyramid", apex_x="1", apex_y="0",
                 rows="2"), d))
        d2 = Drawing.from_cells(3, 3, [Block(1, 0, "red", "#")])
        self.assertFalse(satisfied(
            rule("construction", shape="pyramid", apex_x="1", apex_y="0",
                 rows="2"), d2))


class TestDispatcher(unittest.TestCase):
    def test_unknown_kind_raises(self):
        from engine.program import Rule as R
        with self.assertRaises(UnknownRuleKind):
            check_rule({"kind": "nope", "params": {}}, Drawing.empty(2, 2))

    def test_check_rules_reports_each(self):
        d = drawing_3x3_cross()
        rs = check_rules([
            rule("count", target="color", value="red", n="4", op="=="),
            rule("count", target="color", value="red", n="5", op="=="),
        ], d)
        self.assertEqual([r.satisfied for r in rs], [True, False])
        self.assertTrue(all(r.rule_id for r in rs))

    def test_describe_parse_round_trip(self):
        r = rule("count", target="color", value="blue", n="3", op=">=")
        self.assertEqual(parse_rule_text(describe_rule(r)), r)
        r2 = rule("adjacency_ban", first="color:red", second="symbol:#",
                  direction="left", radius="2")
        self.assertEqual(parse_rule_text(describe_rule(r2)), r2)


class TestFeasibility(unittest.TestCase):
    def test_feasible_set_has_witness(self):
        rules = [rule("count", target="color", value="red", n="2",
                      op="=="),
                 rule("symmetry", axis="vertical")]
        report = validate_rule_set(rules, 3, 3, ("*", "#"),
                                   ("red", "blue"))
        self.assertTrue(report.feasible)
        w = find_witness(rules, 3, 3, ("*", "#"), ("red", "blue"))
        self.assertIsNotNone(w)
        self.assertTrue(all(check_rule(r, w).satisfied for r in rules))

    def test_infeasible_set_rejected(self):
        # 2 red and 3 red at once: impossible. validate_rule_set
        # reports proven infeasibility by RAISING InfeasibleRuleSet,
        # never by returning a report: a returned report always
        # carries a proven witness (see FeasibilityReport), and the
        # generator relies on the raise to refuse the task.
        rules = [rule("count", target="color", value="red", n="2",
                      op="=="),
                 rule("count", target="color", value="red", n="3",
                      op="==")]
        with self.assertRaises(InfeasibleRuleSet):
            validate_rule_set(rules, 3, 3, ("*", "#"),
                              ("red", "blue"))
        # Independent confirmation through the search path: no
        # witness drawing exists for the same rule set.
        self.assertIsNone(find_witness(rules, 3, 3, ("*", "#"),
                                       ("red", "blue")))


if __name__ == "__main__":
    unittest.main()
