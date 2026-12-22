#!/usr/bin/env python3
"""Held-out calibration check for bayes_select templates.

Uses ONLY saved replies on disk (no provider calls). Default
input: runs/sol-all-branches-20261220.jsonl -- both scored
waves (216 rows, re-measured 2026-12-22 after wave 2 landed
in the same file; content_error_rate present) are valid;
provider-error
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


def _freq(rows, alpha=1.0):
    counts = collections.Counter(outcome(r) for r in rows)
    return [(counts[k] + alpha) / (len(rows) + 6 * alpha) for k in range(6)]


def _branch_freq(train, branches, alpha=1.0):
    return {b: _freq([r for r in train if r["branch"] == b], alpha)
            for b in branches}


def _preq_variant(rows, prior, templates, branch_freq=None, blend=0.0,
                  gamma=1.0):
    """Prequential log-loss with optional branch-base blending
    of the predictive and optional forgetting (power posterior).
    Blending weight is a declared parameter; choosing it on the
    test set would be leakage, so variants are reported as a
    curve and the nested split below picks parameters."""
    p = list(prior)
    log_loss = 0.0
    for r in rows:
        o = outcome(r)
        pred = [sum(p[h] * templates[h][k] / 1000.0
                    for h in range(len(p))) for k in range(6)]
        if branch_freq is not None and blend > 0:
            bf = branch_freq[r["branch"]]
            pred = [(1 - blend) * pred[k] + blend * bf[k]
                    for k in range(6)]
        log_loss += -math.log(max(pred[o], 1e-300))
        p = [p[h] * templates[h][o] / 1000.0 for h in range(len(p))]
        s = sum(p)
        p = [x / s for x in p]
        if gamma < 1.0:
            p = [x ** gamma for x in p]
            s = sum(p)
            p = [x / s for x in p]
    return log_loss / len(rows), p


def _merge_pattern_mass(templates):
    """Saved rows carry no pattern-match label, so a true
    PatternMatch reply is recorded as content/form failure.
    Marginalizing that mass into ContentHigh is the honest
    observation model for this file (declared variant)."""
    out = []
    for row in templates:
        r = list(row)
        r[3] += r[4]
        r[4] = 0
        out.append(r)
    return out


def calibration_variants(train, test, branches):
    """Improvement attempts judged on the same held-out split,
    plus a stronger per-branch base-rate baseline and a
    reverse split. None of this changes kill clause 2, which
    compares the unmodified selector against global base rate;
    it shows where predictive signal actually lives."""
    uniform = [1.0 / len(TEMPLATES)] * len(TEMPLATES)
    bf = _branch_freq(train, branches, alpha=1.0)
    branch_base_ll = sum(
        -math.log(bf[r["branch"]][outcome(r)]) for r in test) / len(test)
    _, warm = _preq_variant(train, uniform, TEMPLATES)
    merged = _merge_pattern_mass(TEMPLATES)
    _, warm_merged = _preq_variant(train, uniform, merged)
    variants = {
        "branch_base_rate_test_log_loss": branch_base_ll,
        "warm_start_test_log_loss":
            _preq_variant(test, warm, TEMPLATES)[0],
        "pattern_mass_merged_uniform_test_log_loss":
            _preq_variant(test, uniform, merged)[0],
        "pattern_mass_merged_warm_test_log_loss":
            _preq_variant(test, warm_merged, merged)[0],
        "warm_branch_blend_curve": {
            str(w): _preq_variant(test, warm, TEMPLATES, bf, w)[0]
            for w in (0.0, 0.25, 0.5, 0.75, 1.0)},
        "warm_gamma_curve": {
            str(g): _preq_variant(test, warm, TEMPLATES, gamma=g)[0]
            for g in (1.0, 0.98, 0.95, 0.9)},
    }
    # Nested split inside train (3/branch fit, 3/branch judge)
    # picks the blend weight without touching test.
    by_branch = collections.defaultdict(list)
    for r in train:
        by_branch[r["branch"]].append(r)
    sub_train, sub_test = [], []
    for b in sorted(by_branch):
        q = len(by_branch[b]) // 2
        sub_train += by_branch[b][:q]
        sub_test += by_branch[b][q:]
    sub_bf = _branch_freq(sub_train, branches, alpha=1.0)
    _, sub_warm = _preq_variant(sub_train, uniform, TEMPLATES)
    nested = {str(w): _preq_variant(sub_test, sub_warm, TEMPLATES,
                                    sub_bf, w)[0]
              for w in (0.0, 0.25, 0.5, 0.75, 1.0)}
    variants["nested_blend_curve"] = nested
    variants["nested_best_blend"] = min(nested, key=nested.get)
    # Reverse split robustness (train = last half per branch).
    rev_bf = _branch_freq(test, branches, alpha=1.0)
    _, rev_warm = _preq_variant(test, uniform, TEMPLATES)
    variants["reverse_split"] = {
        "global_base_rate": base_rate_log_loss(test, train),
        "branch_base_rate": sum(
            -math.log(rev_bf[r["branch"]][outcome(r)])
            for r in train) / len(train),
        "selector_uniform": _preq_variant(train, uniform, TEMPLATES)[0],
        "selector_warm_branch_blend_0.5":
            _preq_variant(train, rev_warm, TEMPLATES, rev_bf, 0.5)[0],
    }
    return variants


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
        "calibration_variants": calibration_variants(
            train, test, sorted(by_branch)),
    }


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_RUN
    print(json.dumps(report(path), indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
