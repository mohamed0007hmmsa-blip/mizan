#!/usr/bin/env python3
"""Difficulty calibration, local empirical only (2026-12-21).

Question: do declared difficulty levels actually order tasks by observed
difficulty, per branch where saved data exists?

Two evidence sources, no model API calls:
1. Saved run files (recomputed from rows, never from summaries). Scored
   rows only (verdict present, no provider error), deduplicated by task
   id keeping the first scored row; duplicate/provider counts reported.
2. Fresh local generation through the built engine binary across levels,
   measuring structural proxies (board cells, rules, prompt/ideal size,
   occupied fraction, cheap-solver content score, certificate length).

Refutation built in: relational level deterministically sets size
(size = 5 + level//3), so a level correlation may be only a size
correlation. We therefore also generate (a) level sweep at fixed size and
(b) level sweep at fixed size+symbols+rules, where only the colour
palette (2 + level//5, capped) still moves.

Output: one JSON object on stdout. Exit 0 on success.
"""
import json
import math
import os
import subprocess
import sys
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # rust/
PARENT = os.path.dirname(ROOT)
BIN = os.path.join(ROOT, "target", "release", "symbol-engine")


# ---------- statistics (exact, small-n honest) ----------

def ranks(xs):
    order = sorted(range(len(xs)), key=lambda i: xs[i])
    out = [0.0] * len(xs)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        avg = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            out[order[k]] = avg
        i = j + 1
    return out


def spearman(xs, ys):
    """Spearman rho with tie-averaged ranks; None if either side constant."""
    if len(xs) < 3 or len(set(xs)) < 2 or len(set(ys)) < 2:
        return None
    rx, ry = ranks(xs), ranks(ys)
    mx, my = sum(rx) / len(rx), sum(ry) / len(ry)
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    den = math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))
    return num / den if den else None


def level_table(rows):
    """rows: list of (level, verdict, content_error). Per-level aggregates
    plus exact pairwise inversion counts between level means.

    An inversion = a higher declared level looking EASIER: strict rate
    strictly higher, or mean content error strictly lower, than a lower
    level. Ties are neither concordant nor inversions."""
    by = defaultdict(list)
    for lv, v, ce in rows:
        by[lv].append((v, ce))
    levels = sorted(by)
    table = []
    for lv in levels:
        rs = by[lv]
        table.append({
            "level": lv, "n": len(rs),
            "strict": sum(1 for v, _ in rs if v == 1),
            "strict_rate": sum(1 for v, _ in rs if v == 1) / len(rs),
            "mean_content_error": sum(ce for _, ce in rs) / len(rs),
        })
    inv_s = inv_e = pairs = 0
    inv_named = []
    for i in range(len(table)):
        for j in range(i + 1, len(table)):
            pairs += 1
            a, b = table[i], table[j]
            if b["strict_rate"] > a["strict_rate"]:
                inv_s += 1
                inv_named.append(f"strict L{a['level']}({a['strict']}/{a['n']})"
                                   f"<L{b['level']}({b['strict']}/{b['n']})")
            if b["mean_content_error"] < a["mean_content_error"]:
                inv_e += 1
                inv_named.append(f"cerr L{a['level']}({a['mean_content_error']:.3f})"
                                   f">L{b['level']}({b['mean_content_error']:.3f})")
    return {
        "n": len(rows), "levels": table, "level_pairs": pairs,
        "strict_inversions": inv_s, "cerr_inversions": inv_e,
        "inversions_named": inv_named,
        "spearman_level_verdict": spearman([r[0] for r in rows], [r[1] for r in rows]),
        "spearman_level_cerr": spearman([r[0] for r in rows], [r[2] for r in rows]),
    }


# ---------- saved run files ----------

def load_scored(path):
    """Return (deduped scored rows, counts). A scored row has a verdict
    (top-level or nested under 'score') and no provider error."""
    raw = [json.loads(l) for l in open(path) if l.strip()]
    scored, seen, dup = [], set(), 0
    provider_err = 0
    for r in raw:
        if r.get("error"):
            provider_err += 1
            continue
        v = r.get("verdict")
        ce = r.get("content_error_rate")
        if v is None and isinstance(r.get("score"), dict):
            v = r["score"].get("verdict")
            ce = r["score"].get("content_error_rate")
        if v is None:
            continue
        tid = r.get("id") or r.get("task_id")
        if tid in seen:
            dup += 1
            continue
        seen.add(tid)
        scored.append((r, float(v), float(ce or 0.0)))
    return scored, {"raw_rows": len(raw), "scored_deduped": len(scored),
                    "duplicate_scored_rows": dup, "provider_error_rows": provider_err}


def saved_analysis():
    out = {}

    # Sol all-branches both waves (216 scored; 109 provider-error
    # rows from the failed wave-2 attempt excluded as errors)
    scored, counts = load_scored(os.path.join(ROOT, "runs/sol-all-branches-20261220.jsonl"))
    branches = defaultdict(list)
    for r, v, ce in scored:
        branches[r["branch"]].append((r, v, ce))
    sol = {"counts": counts, "branches": {}}
    distort_order = {"insert": 1, "substitute": 2, "chain-insert": 3}
    for branch, rs in sorted(branches.items()):
        if all(r.get("level") is not None for r, _, _ in rs):
            axis, rows = "level", [(float(r["level"]), v, ce) for r, v, ce in rs]
        elif branch == "noise-channel":
            axis = "density"
            rows = [(float(r["params"]["density"]), v, ce) for r, v, ce in rs]
        elif branch == "noise-distort-letter":
            axis = "mode_order(insert<substitute<chain-insert)"
            rows = [(float(distort_order[r["params"]["mode"]]), v, ce) for r, v, ce in rs]
        else:
            sol["branches"][branch] = {
                "axis": None, "n": len(rs),
                "strict": sum(1 for _, v, _ in rs if v == 1),
                "note": "no declared difficulty axis in saved rows; ordering untestable"}
            continue
        t = level_table(rows)
        t["axis"] = axis
        sol["branches"][branch] = t
    out["sol_wave1"] = sol

    # Noise + distortion ladders (declared L1..L4 / L1..L3)
    for name, rel in [
        ("noise_muse", "runs/noise-ladder-muse-20261218.jsonl"),
        ("noise_deepseek", "runs/noise-ladder-deepseek1214-20261218.jsonl"),
        ("noise_sol", "runs/noise-ladder-sol-20261218.jsonl"),
        ("distort_muse", "runs/distort-ladder-muse-20261218.jsonl"),
        ("distort_deepseek", "runs/distort-ladder-deepseek1214-20261218.jsonl"),
    ]:
        scored, counts = load_scored(os.path.join(ROOT, rel))
        rows = [(float(r["level"]), v, ce) for r, v, ce in scored]
        out[name] = {"counts": counts, **level_table(rows)}

    # Relational compare (root runs/, levels 0.. in params)
    for name, rel in [
        ("relational_compare_deepseek", "runs/relational-compare-deepseek1214-20261218.jsonl"),
        ("relational_compare_muse", "runs/relational-compare-muse-20261218.jsonl"),
    ]:
        scored, counts = load_scored(os.path.join(PARENT, rel))
        rows = [(float(r["params"]["level"]), v, ce) for r, v, ce in scored]
        modes = sorted({str(r["params"].get("mode")) for r, _, _ in scored})
        out[name] = {"counts": counts, "modes": modes, **level_table(rows)}

    # Spatial batteries: declared axis = size. Permuted families excluded:
    # known 2026-12-19 bug (permuted prompts byte-identical, scoring
    # inverted) makes those rows a different ruler.
    for name, rel in [
        ("spatial_sol_final", "runs/final-rust-sol-20261218.jsonl"),
        ("spatial_deepseek_final", "runs/final-rust-deepseek1214-20261218.jsonl"),
        ("spatial_muse", "runs/muse-results-20261218.jsonl"),
        ("spatial_sol_retest", "runs/current-retest-sol-20261220.jsonl"),
    ]:
        scored, counts = load_scored(os.path.join(ROOT, rel))
        kept = [(r, v, ce) for r, v, ce in scored if "permuted" not in str(r.get("family"))]
        rows = [(float(r["size"]), v, ce) for r, v, ce in kept]
        fam = defaultdict(list)
        for r, v, ce in kept:
            fam[r["family"]].append((float(r["size"]), v, ce))
        out[name] = {"counts": counts, "excluded_permuted": len(scored) - len(kept),
                     "axis": "size", **level_table(rows),
                     "per_family": {f: level_table(rs) for f, rs in sorted(fam.items())}}
    return out


# ---------- fresh generation proxies ----------

def gen_extension(name, seed, params):
    args = [BIN, "extension", "gen", "--name", name, "--seed", str(seed)]
    for k, v in params.items():
        args += ["--param", f"{k}={v}"]
    p = subprocess.run(args, capture_output=True, text=True, timeout=120)
    if p.returncode != 0:
        return {"error": p.stderr.strip()[:200]}
    return json.loads(p.stdout)


def proxies(name, task):
    md = task.get("metadata", {})
    ideal = task.get("ideal", "")
    tokens = ideal.replace("\n", " ").split()
    out = {"prompt_chars": len(task.get("prompt", "")),
           "ideal_chars": len(ideal), "ideal_tokens": len(tokens),
           "certificate_chars": len(md.get("certificate", "")),
           "unique": task.get("unique")}
    for k in ("size", "symbols", "rules", "rule_kinds", "interaction_edges",
              "interaction_cycles", "classes", "depth", "layers"):
        if k in md:
            try:
                out[k] = float(md[k])
            except ValueError:
                pass
    if name == "relational-rules" and "size" in out and "symbols" in out:
        cells = out["size"] ** 2
        out["cells"] = cells
        out["occupied_fraction"] = out["symbols"] / cells
        # cheap solver: all-empty board scores the empty fraction
        out["cheap_empty_content"] = 1.0 - out["occupied_fraction"]
    if name == "mosaic" and tokens:
        from collections import Counter
        out["cheap_majority_content"] = Counter(tokens).most_common(1)[0][1] / len(tokens)
        out["distinct_tokens"] = len(set(tokens))
    return out


def sweep(name, levels, seeds, extra=None):
    per_level = {}
    all_rows = []
    for lv in levels:
        ps = []
        for s in seeds:
            params = {"level": lv}
            if extra:
                params.update(extra)
            t = gen_extension(name, s, params)
            if "error" in t:
                ps.append({"error": t["error"]})
            else:
                p = proxies(name, t)
                ps.append(p)
                all_rows.append((lv, p))
        ok = [p for p in ps if "error" not in p]
        agg = {"n_ok": len(ok), "n_err": len(ps) - len(ok)}
        if ok:
            for k in ok[0]:
                if isinstance(ok[0][k], (int, float)):
                    agg["mean_" + k] = sum(p[k] for p in ok) / len(ok)
        per_level[str(lv)] = agg
    # monotonicity of each proxy vs level, over individual tasks
    mono = {}
    if all_rows:
        for k in all_rows[0][1]:
            if isinstance(all_rows[0][1][k], (int, float)):
                xs = [lv for lv, p in all_rows if k in p]
                ys = [p[k] for lv, p in all_rows if k in p]
                mono[k] = spearman(xs, ys)
    return {"per_level": per_level, "spearman_level_vs_proxy": mono,
            "n_tasks": len(all_rows)}


def fresh_analysis():
    seeds = [2026122101, 2026122102, 2026122103, 2026122104, 2026122105]
    out = {}
    out["relational"] = sweep("relational-rules", [0, 8, 14, 24, 40, 56, 80], seeds)
    out["mosaic"] = sweep("mosaic", [0, 8, 12, 16, 24, 32, 40], seeds)
    out["nested_depth3"] = sweep("nested-attack", [8, 14, 24, 40, 56, 80], seeds,
                                 extra={"depth": 3})
    # Refutation A: relational level sweep at FIXED size (symbols+rules grow)
    out["relational_fixed_size13"] = sweep(
        "relational-rules", [0, 8, 14, 24, 40, 56, 80], seeds, extra={"size": 13})
    # Refutation B: fixed size+symbols+rules; only colour palette moves
    out["relational_fixed_all"] = sweep(
        "relational-rules", [0, 8, 24, 56, 80], seeds,
        extra={"size": 13, "symbols": 16, "rules": 54})
    # Spatial families across sizes (declared axis = size)
    spatial = {}
    for fam in ("symmetry", "tiling", "irregular", "pyramid"):
        rows = []
        per = {}
        for size in (5, 9, 13, 17, 21, 25):
            ps = []
            for s in seeds[:3]:
                p = subprocess.run([BIN, "gen", "--seed", str(s), "--family", fam,
                                    "--size", f"{size}x{size}"],
                                   capture_output=True, text=True, timeout=120)
                if p.returncode != 0:
                    continue
                d = json.loads(p.stdout)
                cells = [c for row in d["ideal_rows"] for c in row.split(",")]
                filled = sum(1 for c in cells if not c.startswith("empty"))
                pr = {"cells": float(size * size), "rules": float(len(d["rules"])),
                      "prompt_chars": float(len(d["prompt"])),
                      "filled_fraction": filled / len(cells) if cells else 0.0}
                ps.append(pr)
                rows.append((size, pr))
            if ps:
                per[str(size)] = {"n_ok": len(ps),
                                  **{"mean_" + k: sum(x[k] for x in ps) / len(ps)
                                     for k in ps[0]}}
        mono = {k: spearman([s for s, _ in rows], [p[k] for _, p in rows])
                for k in ("rules", "prompt_chars", "filled_fraction")} if rows else {}
        spatial[fam] = {"per_size": per, "spearman_size_vs_proxy": mono,
                        "n_tasks": len(rows)}
    out["spatial"] = spatial
    return out


def main():
    if not os.path.exists(BIN):
        print(json.dumps({"error": f"engine binary missing: {BIN}"}))
        return 1
    result = {"saved": saved_analysis(), "fresh": fresh_analysis()}
    print(json.dumps(result, ensure_ascii=False, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
