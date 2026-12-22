#!/usr/bin/env python3
"""Tests for the bayes_select held-out calibration check.

The real-file test pins the measured 2026-12-21 verdict as a
regression: on saved Sol wave-1 replies the declared templates
predict held-out outcomes WORSE than base rate, so kill
clause 2 fails and probabilities must not be called calibrated.
If templates change, these numbers must be re-measured and the
research note updated, not silently relaxed.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bayes_calibration_check as bc


class OutcomeMappingTest(unittest.TestCase):
    def test_mapping(self):
        self.assertEqual(bc.outcome(
            {"verdict": 1, "content_error_rate": 0, "form_error_rate": 0}), 0)
        self.assertEqual(bc.outcome(
            {"verdict": 0, "content_error_rate": 0, "form_error_rate": 0.2}), 1)
        self.assertEqual(bc.outcome(
            {"verdict": 0, "content_error_rate": 0.1, "form_error_rate": 0}), 2)
        self.assertEqual(bc.outcome(
            {"verdict": 0, "content_error_rate": 0.9, "form_error_rate": 0}), 3)


class RealSavedRepliesTest(unittest.TestCase):
    def test_heldout_kill_clause_fails_on_saved_sol_wave1(self):
        r = bc.report()
        # Exact denominators: 325 rows = 108 scored wave-1 +
        # 109 provider-error wave-2 + 108 unscored duplicates of
        # wave-1 replies; provider rows excluded, never zero.
        self.assertEqual(r["rows_total"], 325)
        self.assertEqual(r["scored_valid"], 108)
        self.assertEqual(r["provider_errors_excluded"], 109)
        self.assertEqual(len(r["branches"]), 9)
        self.assertTrue(all(v == 12 for v in r["branches"].values()))
        self.assertEqual(r["train_n"], 54)
        self.assertEqual(r["test_n"], 54)
        self.assertEqual(r["pattern_match_observed"], 0)
        self.assertEqual(r["outcome_counts"], {
            "Strict": 60, "FormOnly": 3,
            "ContentLow": 8, "ContentHigh": 37})
        # Measured verdict: selector worse than base rate.
        self.assertFalse(r["kill_clause_2_pass"])
        self.assertLess(r["heldout_logloss_gain"], 0)
        self.assertAlmostEqual(r["selector_test_log_loss"], 1.578, places=2)
        self.assertAlmostEqual(r["base_rate_test_log_loss"], 1.011, places=2)
        # Improvement variants (2026-12-21): every variant helps
        # the raw selector, none beats base rate on held-out.
        # Branch identity is the predictive feature; blending
        # toward branch base rate improves monotonically, i.e.
        # the selector predictive adds nothing on this data.
        v = r["calibration_variants"]
        self.assertAlmostEqual(
            v["branch_base_rate_test_log_loss"], 1.003, places=2)
        self.assertAlmostEqual(v["warm_start_test_log_loss"], 1.600, places=2)
        self.assertAlmostEqual(
            v["pattern_mass_merged_warm_test_log_loss"], 1.417, places=2)
        curve = [v["warm_branch_blend_curve"][str(w)]
                 for w in (0.0, 0.25, 0.5, 0.75, 1.0)]
        self.assertEqual(curve, sorted(curve, reverse=True))
        self.assertGreater(curve[-2], r["base_rate_test_log_loss"])
        self.assertEqual(v["nested_best_blend"], "0.75")
        self.assertGreater(
            v["reverse_split"]["selector_uniform"],
            v["reverse_split"]["global_base_rate"])


if __name__ == "__main__":
    unittest.main()
