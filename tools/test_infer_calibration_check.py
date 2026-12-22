#!/usr/bin/env python3
"""Tests for the v2 infer calibration check.

Pins the exploratory numbers (re-measured 2026-12-22 on both
Sol waves after wave 2 landed in the same file) as regression, and
pins the honesty flags: this is not a clean held-out pass and
the selector stays disabled. If numbers move, re-measure and
update the research note, do not relax silently.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import infer_calibration_check as ic


class RealSavedRepliesTest(unittest.TestCase):
    def test_v2_calibration_numbers_and_honesty_flags(self):
        r = ic.report()
        self.assertEqual(r["rows_total"], 543)
        self.assertEqual(r["scored_valid"], 216)
        self.assertEqual(r["provider_errors_excluded"], 109)
        self.assertEqual(r["train_n"], 108)
        self.assertEqual(r["test_n"], 108)
        self.assertAlmostEqual(r["base_rate_test_log_loss"], 1.0045, places=3)
        self.assertAlmostEqual(r["v1_test_log_loss"], 1.3308, places=3)
        self.assertAlmostEqual(
            r["v2_per_branch_test_log_loss"], 0.9297, places=3)
        self.assertLess(r["v2_per_branch_test_log_loss"],
                        r["base_rate_test_log_loss"])
        self.assertLess(r["v2_per_branch_test_log_loss"],
                        r["v1_test_log_loss"])
        # Per-branch factorization is load-bearing: same fitted
        # params with one global posterior do worse than base.
        self.assertGreater(r["v2_global_test_log_loss"],
                           r["base_rate_test_log_loss"])
        self.assertFalse(r["clean_heldout"])
        self.assertFalse(r["selector_enabled"])


if __name__ == "__main__":
    unittest.main()
