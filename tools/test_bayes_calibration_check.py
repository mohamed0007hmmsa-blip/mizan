#!/usr/bin/env python3
"""Tests for the bayes_select held-out calibration check.

The real-file test pins the re-measured 2026-12-22 verdict as
a regression (wave 2 landed in the same file after the
2026-12-21 wave-1 pin; denominators re-measured, verdict
unchanged): on saved Sol replies the declared templates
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
    def test_heldout_kill_clause_fails_on_saved_sol_two_waves(self):
        r = bc.report()
        # Exact denominators: 543 rows = 216 scored (108 per
        # wave) + 109 provider-error + 218 unscored duplicates;
        # provider rows excluded, never zero.
        self.assertEqual(r["rows_total"], 543)
        self.assertEqual(r["scored_valid"], 216)
        self.assertEqual(r["provider_errors_excluded"], 109)
        self.assertEqual(len(r["branches"]), 9)
        self.assertTrue(all(v == 24 for v in r["branches"].values()))
        self.assertEqual(r["train_n"], 108)
        self.assertEqual(r["test_n"], 108)
        self.assertEqual(r["pattern_match_observed"], 0)
        self.assertEqual(r["outcome_counts"], {
            "Strict": 129, "FormOnly": 4, "ContentLow": 17,
            "ContentHigh": 64, "Other": 2})
        # Measured verdict: selector worse than base rate.
        self.assertFalse(r["kill_clause_2_pass"])
        self.assertLess(r["heldout_logloss_gain"], 0)
        self.assertAlmostEqual(r["selector_test_log_loss"], 1.331, places=2)
        self.assertAlmostEqual(r["base_rate_test_log_loss"], 1.004, places=2)
        # Improvement variants (re-measured 2026-12-22, two
        # waves): every variant helps the raw selector; branch
        # base rate alone now beats global base rate, and the
        # best blend is 0.75 toward branch base rate, pure
        # branch (1.0) essentially tied -- the selector
        # predictive still adds nothing.
        v = r["calibration_variants"]
        self.assertAlmostEqual(
            v["branch_base_rate_test_log_loss"], 0.967, places=2)
        self.assertAlmostEqual(v["warm_start_test_log_loss"], 1.316, places=2)
        self.assertAlmostEqual(
            v["pattern_mass_merged_warm_test_log_loss"], 1.198, places=2)
        curve = [v["warm_branch_blend_curve"][str(w)]
                 for w in (0.0, 0.25, 0.5, 0.75, 1.0)]
        # Monotone improvement up to weight 0.75; pure branch
        # base rate (1.0) is a hair worse than the 0.75 blend.
        self.assertEqual(curve[:-1], sorted(curve[:-1], reverse=True))
        self.assertLess(curve[-2], curve[-1])
        self.assertLess(curve[-2], r["base_rate_test_log_loss"])
        self.assertEqual(v["nested_best_blend"], "1.0")
        self.assertGreater(
            v["reverse_split"]["selector_uniform"],
            v["reverse_split"]["global_base_rate"])


if __name__ == "__main__":
    unittest.main()
