"""Tests for engine.inference: reverse inference items."""

import unittest

from engine.drawing import generate_task
from engine.inference import (
    make_inference_task, make_inference_tasks, verify_inference,
)
from engine.textgen import describe
from tests.factories import task_3x3_cross


def with_description(task):
    task.description = describe(task)
    return task


class TestInferenceItems(unittest.TestCase):
    def test_all_three_kinds_built(self):
        task = with_description(generate_task(seed=4, width=4,
                                              height=4))
        items = make_inference_tasks(task)
        kinds = [i.kind for i in items]
        self.assertIn("resemblance", kinds)
        self.assertIn("general_rule", kinds)
        self.assertEqual(kinds.count("rule"), len(task.rules))

    def test_unknown_kind_rejected(self):
        task = generate_task(seed=4, width=4, height=4)
        with self.assertRaises(ValueError):
            make_inference_task(task, "nope")

    def test_rule_item_ideal_answer_is_a_rule(self):
        task = with_description(generate_task(seed=4, width=4,
                                              height=4))
        item = make_inference_task(task, "rule", 0)
        self.assertEqual(item.kind, "rule")
        self.assertTrue(item.ideal_answer.startswith("RULE "))
        self.assertEqual(item.source_rule_ids, [item.ideal_answer])

    def test_general_rule_needs_description(self):
        task = generate_task(seed=4, width=4, height=4)
        task.description = ""
        with self.assertRaises(ValueError):
            make_inference_task(task, "general_rule")


class TestInferenceVerification(unittest.TestCase):
    def test_ideal_answers_score_one(self):
        task = with_description(generate_task(seed=4, width=4,
                                              height=4))
        for item in make_inference_tasks(task):
            result = verify_inference(item, item.ideal_answer)
            self.assertEqual(result.result, 1.0, item.kind)
            self.assertTrue(result.correct)

    def test_wrong_rule_scores_zero(self):
        task = with_description(generate_task(seed=4, width=4,
                                              height=4))
        item = make_inference_task(task, "rule", 0)
        wrong = "RULE count target=color value=green n=99 op=="
        result = verify_inference(item, wrong)
        self.assertEqual(result.result, 0.0)
        self.assertFalse(result.correct)

    def test_wrong_label_scores_zero(self):
        task = with_description(generate_task(seed=4, width=4,
                                              height=4))
        item = make_inference_task(task, "resemblance")
        result = verify_inference(item, "definitely not the shape")
        self.assertEqual(result.result, 0.0)

    def test_alias_accepted(self):
        task = with_description(generate_task(seed=4, width=4,
                                              height=4))
        item = make_inference_task(task, "resemblance")
        if item.aliases:
            result = verify_inference(item, item.aliases[0])
            self.assertEqual(result.result, 1.0)

    def test_general_rule_missing_one_scores_zero(self):
        task = with_description(generate_task(seed=4, width=4,
                                              height=4))
        item = make_inference_task(task, "general_rule")
        lines = item.ideal_answer.split("\n")
        self.assertGreaterEqual(len(lines), 2)
        result = verify_inference(item, "\n".join(lines[:-1]))
        self.assertEqual(result.result, 0.0)

    def test_general_rule_reordered_scores_one(self):
        task = with_description(generate_task(seed=4, width=4,
                                              height=4))
        item = make_inference_task(task, "general_rule")
        lines = item.ideal_answer.split("\n")
        result = verify_inference(item, "\n".join(reversed(lines)))
        self.assertEqual(result.result, 1.0)


if __name__ == "__main__":
    unittest.main()
