#!/usr/bin/env python3
"""Held-out calibration check for bayes_select templates.

Uses ONLY saved replies on disk (no provider calls). Default
input: runs/sol-all-branches-20261220.jsonl -- wave 1 scored
rows (content_error_rate present) are valid; provider-error
rows (verdict null, error set) are excluded and counted
separately, never scored as zero.

Method (declared before looking at the verdict, matching
research/bayes-select-20261221.md kill clause 2):
- Outcome mapping identical to bayes_select::Outcome::from_reply
  with pattern_matched=False (saved rows carry no pattern-match
  label, so PatternMatch is never observed -- stated, not hidden).
- Hypotheses: NoWeakness, FormExecution, ContentPlanning,
  Weakness(other-target), Unknown, uniform prior, generic-probe
  template rows from bayes_select::template_likelihood.
- Stratified split: first 6 scored rows per branch = train
  (base-rate counts), last 6 per branch = held-out test.
- Selector score: prequential log-loss on test (predict, then
  update), starting from uniform prior.
- Baseline: base-rate frequencies from train, Laplace alpha=1
  over 6 outcomes, scored on the same test rows.
Kill clause 2 passes only if selector log-loss < base-rate.
"""

import collections
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_RUN = ROOT / "runs" / "sol-all-branches-20261220.jsonl"

# [Strict, FormOnly, ContentLow, ContentHigh, PatternMatch, Other]
TEMPLATES = [
    [700, 100, 100, 30, 20, 50],    # NoWeakness
    [250, 450, 150, 30, 20, 100],   # FormExecution
    [150, 50, 300, 350, 50, 100],   # ContentPlanning
    [600, 100, 120, 50, 30, 100],   # Weakness, other target
    [200, 150, 200, 200, 100, 150],  # Unknown
]
OUTCOME_NAMES = ["Strict", "FormOnly", "ContentLow",
                 "ContentHigh", "PatternMatch", "Other"]


def outcome(row):
    if row["verdict"] == 1:
        return 0
    if row["content_error_rate"] <= 0 and row["form_error_rate"] > 0:
        return 1
    if 0 < row["content_error_rate"] <= 0.25:
        return 2
    if row["content_error_rate"] > 0.25:
        return 3
    return 5


def load(path):
    rows = [json.loads(line) for line in Path(path).read_text().splitlines()
            if line.strip()]
    scored = [r for r in rows if "content_error_rate" in r]
    provider = [r for r in rows if r.get("error")]
    return rows, scored, provider


def prequential(rows):
    p = [1.0 / len(TEMPLATES)] * len(TEMPLATES)
    log_loss = 0.0
    brier = 0.0
    for r in rows:
        o = outcome(r)
        pred = [sum(p[h] * TEMPLATES[h][k] / 1000.0
                    for h in range(len(p))) for k in range(6)]
        log_loss += -math.log(pred[o])
        brier += sum((pred[k] - (1.0 if k == o else 0.0)) ** 2
                     for k in range(6))
        p = [p[h] * TEMPLATES[h][o] / 1000.0 for h in range(len(p))]
        s = sum(p)
        p = [x / s for x in p]
    n = len(rows)
    return log_loss / n, brier / n, p


def base_rate_log_loss(train, test, alpha=1.0):
    counts = collections.Counter(outcome(r) for r in train)
    denom = len(train) + alpha * 6
    return sum(-math.log((counts[outcome(r)] + alpha) / denom)
               for r in test) / len(test)


def report(path=DEFAULT_RUN):
    rows, scored, provider = load(path)
    by_branch = collections.defaultdict(list)
    for r in scored:
        by_branch[r["branch"]].append(r)
    train, test = [], []
    for branch in sorted(by_branch):
        half = len(by_branch[branch]) // 2
        train += by_branch[branch][:half]
        test += by_branch[branch][half:]
    sel_ll, sel_brier, final_p = prequential(test)
    base_ll = base_rate_log_loss(train, test)
    all_ll, all_brier, all_p = prequential(scored)
    return {
        "file": str(path),
        "rows_total": len(rows),
        "scored_valid": len(scored),
        "provider_errors_excluded": len(provider),
        "branches": {b: len(v) for b, v in sorted(by_branch.items())},
        "outcome_counts": {OUTCOME_NAMES[k]: v for k, v in
                           sorted(collections.Counter(
                               outcome(r) for r in scored).items())},
        "train_n": len(train),
        "test_n": len(test),
        "selector_test_log_loss": sel_ll,
        "selector_test_brier": sel_brier,
        "base_rate_test_log_loss": base_ll,
        "heldout_logloss_gain": base_ll - sel_ll,
        "kill_clause_2_pass": sel_ll < base_ll,
        "selector_all_log_loss": all_ll,
        "selector_all_brier": all_brier,
        "final_posterior_test": final_p,
        "final_posterior_all": all_p,
        "pattern_match_observed": sum(
            1 for r in scored if outcome(r) == 4),
    }


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_RUN
    print(json.dumps(report(path), indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
