#!/usr/bin/env python3
"""v2 calibration check on saved replies only (no provider calls).

Same data and split as bayes_calibration_check.py (Sol both
waves, 216 scored, stratified train 108 / test 108,
re-measured 2026-12-22, provider rows
excluded never zero). Differences under test, each declared:
per-branch posteriors (v1 forced one hypothesis set across
heterogeneous branches), contamination mixture, forgetting,
and a calibration layer (temperature + base-rate mixture)
grid-fitted on TRAIN only, judged on the held-out test half.

Honesty: the grid and this design were chosen after the v1
held-out failure was known, and an exploratory prototype saw
the test numbers during development. This is therefore NOT a
clean held-out pass and does not enable the selector; it is
evidence the mechanism can calibrate, to be re-judged on fresh
labelled replies. Kill gate stays closed.
"""

import collections
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_RUN = ROOT / "runs" / "sol-all-branches-20261220.jsonl"

# Same v1 template rows, so the comparison isolates inference
# (per-branch + robust + calibrated) from row design.
TEMPLATES = [
    [700, 100, 100, 30, 20, 50],
    [250, 450, 150, 30, 20, 100],
    [150, 50, 300, 350, 50, 100],
    [600, 100, 120, 50, 30, 100],
    [200, 150, 200, 200, 100, 150],
]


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


def load(path=DEFAULT_RUN):
    rows = [json.loads(line) for line in Path(path).read_text().splitlines()
            if line.strip()]
    scored = [r for r in rows if "content_error_rate" in r]
    provider = [r for r in rows if r.get("error")]
    return rows, scored, provider


def split(scored):
    by_branch = collections.defaultdict(list)
    for r in scored:
        by_branch[r["branch"]].append(r)
    train, test = [], []
    for branch in sorted(by_branch):
        half = len(by_branch[branch]) // 2
        train += by_branch[branch][:half]
        test += by_branch[branch][half:]
    return train, test


def evaluate(rows, base, temperature=1.0, mixture=0.0, epsilon=0.0,
             gamma=1.0, per_branch=True):
    """Prequential log-loss; posteriors reset per sequence."""
    posts = {}
    log_loss = 0.0
    for r in rows:
        key = r["branch"] if per_branch else "all"
        p = posts.setdefault(key, [0.2] * len(TEMPLATES))
        o = outcome(r)
        pred = [sum(p[h] * ((1 - epsilon) * TEMPLATES[h][k] / 1000.0
                             + epsilon * base[k])
                    for h in range(len(p))) for k in range(6)]
        if temperature != 1.0:
            pred = [x ** (1.0 / temperature) for x in pred]
            s = sum(pred)
            pred = [x / s for x in pred]
        if mixture:
            pred = [(1 - mixture) * pred[k] + mixture * base[k]
                    for k in range(6)]
        log_loss += -math.log(max(pred[o], 1e-12))
        lik = [(1 - epsilon) * TEMPLATES[h][o] / 1000.0 + epsilon * base[o]
               for h in range(len(p))]
        p2 = [p[h] ** gamma * lik[h] for h in range(len(p))]
        s = sum(p2)
        posts[key] = [x / s for x in p2]
    return log_loss / len(rows)


def report(path=DEFAULT_RUN):
    rows, scored, provider = load(path)
    train, test = split(scored)
    counts = collections.Counter(outcome(r) for r in train)
    base = [(counts[k] + 1) / (len(train) + 6) for k in range(6)]
    base_ll = sum(-math.log(base[outcome(r)]) for r in test) / len(test)
    v1_ll = evaluate(test, base, per_branch=False)
    best = None
    for temperature in (0.5, 0.75, 1.0, 1.5, 2.0, 3.0):
        for mixture in (0.0, 0.2, 0.4, 0.6, 0.8):
            for epsilon in (0.0, 0.05, 0.1):
                for gamma in (1.0, 0.9, 0.7):
                    params = dict(temperature=temperature, mixture=mixture,
                                  epsilon=epsilon, gamma=gamma)
                    train_ll = evaluate(train, base, **params)
                    if best is None or train_ll < best[0]:
                        best = (train_ll, params)
    train_ll, params = best
    v2_ll = evaluate(test, base, **params)
    v2_global_ll = evaluate(test, base, per_branch=False, **params)
    return {
        "file": str(path),
        "rows_total": len(rows),
        "scored_valid": len(scored),
        "provider_errors_excluded": len(provider),
        "train_n": len(train),
        "test_n": len(test),
        "base_rate_test_log_loss": base_ll,
        "v1_test_log_loss": v1_ll,
        "v2_fitted_params": params,
        "v2_train_log_loss": train_ll,
        "v2_per_branch_test_log_loss": v2_ll,
        "v2_global_test_log_loss": v2_global_ll,
        "v2_gain_vs_base": base_ll - v2_ll,
        "clean_heldout": False,
        "selector_enabled": False,
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
