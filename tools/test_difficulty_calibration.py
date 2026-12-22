#!/usr/bin/env python3
"""Tests for difficulty_calibration statistics + saved-data invariants.
Run: python3 -m pytest tools/test_difficulty_calibration.py -q
(or plain python3 tools/test_difficulty_calibration.py)"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from difficulty_calibration import level_table, load_scored, spearman, ROOT


def test_spearman_perfect_and_reversed():
    assert spearman([1, 2, 3, 4], [10, 20, 30, 40]) == 1.0
    assert spearman([1, 2, 3, 4], [40, 30, 20, 10]) == -1.0


def test_spearman_ties_and_constant():
    assert spearman([1, 1, 2, 2], [0, 0, 1, 1]) == 1.0
    assert spearman([1, 2, 3], [5, 5, 5]) is None
    assert spearman([1, 2], [1, 2]) is None


def test_level_table_inversions_exact():
    # L1: 1/2 strict cerr .5 ; L2: 2/2 strict cerr 0 -> both inversions
    t = level_table([(1, 1, 0.0), (1, 0, 1.0), (2, 1, 0.0), (2, 1, 0.0)])
    assert t["level_pairs"] == 1
    assert t["strict_inversions"] == 1 and t["cerr_inversions"] == 1
    # monotone harder: no inversions
    t2 = level_table([(1, 1, 0.0), (1, 1, 0.0), (2, 0, 0.5), (3, 0, 1.0)])
    assert t2["strict_inversions"] == 0 and t2["cerr_inversions"] == 0
    # tie is not an inversion
    t3 = level_table([(1, 1, 0.0), (2, 1, 0.0)])
    assert t3["strict_inversions"] == 0 and t3["cerr_inversions"] == 0


def test_sol_two_waves_saved_counts():
    scored, counts = load_scored(os.path.join(ROOT, "runs/sol-all-branches-20261220.jsonl"))
    # 216 valid tasks (108 per wave, re-measured 2026-12-22);
    # 109 provider-error rows excluded, never zeros
    assert counts["scored_deduped"] == 216
    assert counts["provider_error_rows"] == 109
    assert sum(1 for _, v, _ in scored if v == 1) == 129


def test_noise_ladder_counts():
    for rel in ("runs/noise-ladder-muse-20261218.jsonl",
                "runs/noise-ladder-deepseek1214-20261218.jsonl",
                "runs/noise-ladder-sol-20261218.jsonl"):
        scored, counts = load_scored(os.path.join(ROOT, rel))
        assert counts["scored_deduped"] == 40, rel


if __name__ == "__main__":
    for name, fn in sorted(dict(globals()).items()):
        if name.startswith("test_"):
            fn()
            print("ok", name)
    print("all tests passed")
