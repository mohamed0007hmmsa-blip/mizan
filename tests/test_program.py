"""Tests for engine.program: Rule / Task canonical form."""

import unittest

from engine.program import (
    RULE_KINDS, Rule, Task, rule_params, rule_sort_key,
)
from tests.factories import (
    ALPHABET, COLORS, drawing_3x3_cross, rule, task_3x3_cross,
)


class TestRuleParams(unittest.TestCase):
    def test_rule_params_sorted(self):
        params = rule_params("count", n="3", op="==", target="color",
                             value="blue")
        self.assertEqual(params, (("n", "3"), ("op", "=="),
                                  ("target", "color"), ("value", "blue")))

    def test_rule_params_wrong_keys(self):
        with self.assertRaises(ValueError):
            rule_params("count", target="color", value="blue", n="3")

    def test_rule_params_unknown_kind(self):
        with self.assertRaises(ValueError):
            rule_params("nope", x="1")

    def test_rule_params_space_rejected(self):
        with self.assertRaises(ValueError):
            rule_params("count", target="color", value="bl ue",
                        n="3", op="==")


class TestRule(unittest.TestCase):
    def test_unknown_kind_rejected(self):
        with self.assertRaises(ValueError):
            Rule(kind="nope", params=())

    def test_non_canonical_params_rejected(self):
        with self.assertRaises(ValueError):
            Rule(kind="count", params=(("n", "3"),))

    def test_get(self):
        r = rule("count", target="color", value="blue", n="3", op="==")
        self.assertEqual(r.get("n"), "3")
        with self.assertRaises(KeyError):
            r.get("missing")

    def test_equality_by_content(self):
        a = rule("count", target="color", value="blue", n="3", op="==")
        b = rule("count", value="blue", n="3", op="==", target="color")
        self.assertEqual(a, b)

    def test_dict_round_trip(self):
        r = rule("tiling", period_x="2", period_y="3")
        self.assertEqual(Rule.from_dict(r.to_dict()), r)

    def test_sort_key_orders_by_kind_then_params(self):
        rs = [rule("tiling", period_x="2", period_y="2"),
              rule("count", target="color", value="blue", n="1", op="==")]
        self.assertEqual(sorted(rs, key=rule_sort_key),
                         [rs[1], rs[0]])

    def test_all_kinds_buildable(self):
        # Every registered kind builds a rule from its required
        # parameters (values chosen to be valid tokens).
        samples = {
            "count": dict(target="color", value="blue", n="1", op="=="),
            "percentage": dict(target="color", value="blue", p="50",
                               op="=="),
            "mixed": dict(target="color", value1="blue", n1="1",
                          value2="red", p2="50"),
            "equal_division": dict(target="color", values="red,blue",
                                   each="1"),
            "adjacency_ban": dict(first="color:red", second="color:blue",
                                  direction="any", radius="1"),
            "adjacency_require": dict(first="color:red",
                                      second="color:blue",
                                      direction="any", radius="1"),
            "position": dict(x="0", y="0", color="red", symbol="#"),
            "symmetry": dict(axis="vertical"),
            "tiling": dict(period_x="2", period_y="2"),
            "exclusion": dict(x0="0", y0="0", x1="1", y1="1"),
            "construction": dict(shape="pyramid", apex_x="1", apex_y="0",
                                 rows="2"),
        }
        self.assertEqual(set(samples), set(RULE_KINDS))
        for kind, values in samples.items():
            rule(kind, **values)


class TestTask(unittest.TestCase):
    def test_rules_sorted_in_post_init(self):
        t = task_3x3_cross()
        self.assertEqual([r.kind for r in t.rules],
                         sorted(r.kind for r in t.rules))

    def test_empty_ideal_rejected(self):
        from engine.blocks import Drawing
        with self.assertRaises(ValueError):
            Task(task_id="T", seed=0, width=2, height=2,
                 shape_kind="cross", symbol_mode="constrained",
                 allowed_symbols=ALPHABET, allowed_colors=COLORS,
                 rules=(), ideal=Drawing.empty(2, 2))

    def test_ideal_size_mismatch_rejected(self):
        with self.assertRaises(ValueError):
            Task(task_id="T", seed=0, width=2, height=2,
                 shape_kind="cross", symbol_mode="constrained",
                 allowed_symbols=ALPHABET, allowed_colors=COLORS,
                 rules=(), ideal=drawing_3x3_cross())

    def test_equality_includes_unique_verdict(self):
        a = task_3x3_cross()
        b = task_3x3_cross()
        self.assertEqual(a, b)
        b.unique = True
        self.assertNotEqual(a, b)

    def test_equality_ignores_description_and_detail(self):
        a = task_3x3_cross()
        b = task_3x3_cross()
        b.description = "different text"
        b.uniqueness_detail = "different provenance"
        self.assertEqual(a, b)

    def test_dict_round_trip(self):
        t = task_3x3_cross()
        t.description = "TASK T00000001\nEND\n"
        self.assertEqual(Task.from_dict(t.to_dict()), t)

    def test_n_rules_and_ideal_drawing(self):
        t = task_3x3_cross()
        self.assertEqual(t.n_rules, 2)
        self.assertEqual(t.ideal_drawing, drawing_3x3_cross())


if __name__ == "__main__":
    unittest.main()
