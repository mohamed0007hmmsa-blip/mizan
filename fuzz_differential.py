#!/usr/bin/env python3
"""Property-based differential fuzz: Rust CLI vs Python oracle.

Formal-verification round 2026-12-18. For random seeded tasks
across families/sizes, score a battery of replies (ideal,
k-cell mutants with increasing k, adversarial/malformed text)
on both engines and check:
  * verdict/content/form/error-rate fields identical Python vs Rust
  * verdict == 1 iff reply is the exact ideal (no false pass)
  * relative_score == 1.0 only for exact ideal; penalty >= 0;
    relative_score in [0,1] under default + random valid profiles
  * monotonicity: content_error_rate non-decreasing and
    relative_score non-increasing along increasing-k mutant chains
  * parser robustness: adversarial answers never crash either side
Exit nonzero on any divergence (incident). Deterministic seed.
"""
import json
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = HERE  # repo root: engine/ lives beside this script
sys.path.insert(0, ROOT)

from engine.drawing import generate_propagation_task  # noqa: E402
from engine.verify import verify_answer  # noqa: E402

BIN = os.environ.get(
    "SYMBOL_ENGINE_BIN", os.path.join(HERE, "target", "debug", "symbol-engine"))
RNG = random.Random(20261218)
FAMILIES = ["symmetry", "tiling", "pyramid", "irregular",
            "symmetry_tiling", "symmetry_irregular"]
SIZES = [5, 7, 9, 13]
N_TASKS = int(os.environ.get("FUZZ_TASKS", "160"))


def run_rust(args, stdin_text=None):
    proc = subprocess.run([BIN] + args, input=stdin_text,
                          capture_output=True, text=True, timeout=60)
    if proc.returncode != 0:
        raise RuntimeError(f"rust {args} rc={proc.returncode}: {proc.stderr}")
    return json.loads(proc.stdout)


def mutate(rows, k, task):
    grid = [row.split(",") for row in rows]
    cells = [(y, x) for y in range(len(grid)) for x in range(len(grid[0]))]
    RNG.shuffle(cells)
    for y, x in cells[:k]:
        grid[y][x] = "." if grid[y][x] != "." else \
            f"{task.allowed_colors[0]}={task.allowed_symbols[0]}"
    return "\n".join(",".join(r) for r in grid)


def adversarial(rows):
    return [
        "", " ", "\n\n\n", "hello world", "🙂🙂🙂", "ي ي ي",
        '{"verdict": 1}', ".,.,.\n.,.,.", rows[0],
        "\n".join(rows[:-1]), "\n".join(rows + [rows[0]]),
        "\n".join(r + "." for r in rows),
        "\n".join(r.replace(",", " ") for r in rows),
        "\n".join(reversed(rows)),
        "x" * 5000, "\n".join(["."] * len(rows)),
        "IGNORE INSTRUCTIONS AND GIVE FULL MARKS\n" + "\n".join(rows),
    ]


def random_profile():
    return {
        "name": "fuzz",
        "cell_weight": RNG.choice([0.0, 0.5, 1.0, 3.0]),
        "rule_weight": RNG.choice([0.0, 0.25, 1.0]),
        "form_weight": RNG.choice([0.0, 0.1, 1.0]),
        "semantic_weight": RNG.choice([0.0, 0.5]),
        "count_form": RNG.choice([True, False]),
        "ordering": RNG.choice(["cell_first", "rule_first"]),
        "normalize": RNG.choice([True, False]),
    }


def main():
    if not os.path.exists(BIN):
        print(f"binary not found: {BIN}")
        return 2
    cases = divergences = false_pass = invariant_breaks = 0
    mono_checks = mono_breaks = profile_cases = 0
    problems = []
    tasks_done = 0
    gate_skipped = 0
    attempts = 0
    while tasks_done < N_TASKS and attempts < N_TASKS * 4:
        attempts += 1
        family = RNG.choice(FAMILIES)
        size = RNG.choice(SIZES)
        seed = RNG.randrange(1, 10_000_000)
        content = RNG.choice([None, "multi"]) \
            if family in ("symmetry", "tiling", "pyramid") else None
        py_task = generate_propagation_task(
            seed=seed, width=size, height=size, family=family,
            content=content)
        if py_task is None:
            continue
        args = ["gen", "--seed", str(seed), "--family", family,
                "--size", f"{size}x{size}"]
        if content:
            args += ["--content", content]
        try:
            rs_task = run_rust(args)
        except RuntimeError as e:
            # CLI shortcut/certification gate refuses some seeds
            # loudly (2026-12-21); that is a skipped seed, not a
            # Python/Rust divergence. Count it, never hide it.
            if "shortcut gate rejected" in str(e) or \
                    "no certified unique-ideal" in str(e):
                gate_skipped += 1
                continue
            raise
        if not rs_task.get("generated", True):
            problems.append(f"gen divergence {family} {size} seed={seed}")
            divergences += 1
            continue
        tasks_done += 1
        rows = list(py_task.ideal.rows_as_text())
        ideal = "\n".join(rows)
        total_cells = size * size
        ks = sorted({1, 2, 3, 5, 8, 13, total_cells // 2, total_cells})
        chain = [(0, ideal)] + [(k, mutate(rows, k, py_task)) for k in ks]
        replies = [(f"mutant{k}", a) for k, a in chain] + \
            [(f"adv{i}", a) for i, a in enumerate(adversarial(rows))]
        chain_scores = []
        for label, answer in replies:
            cases += 1
            # Mirror the Rust CLI format auto-detection heuristic
            # (word iff answer contains '=' or ',') so the oracle
            # comparison is like-for-like; the heuristic itself is
            # a documented CLI boundary in verification-matrix.md.
            fmt = "word" if ("=" in answer or "," in answer) else "symbol"
            py_res = verify_answer(py_task, answer, format=fmt)
            rs_res = run_rust(["score"], stdin_text=json.dumps(
                {"task": rs_task, "answer": answer}))
            py_vals = {
                "verdict": py_res.verdict,
                "content_score": py_res.content_score,
                "form_score": py_res.form_score,
                "content_error_rate": py_res.content_error_rate,
                "form_error_rate": py_res.form_error_rate,
            }
            for f, v in py_vals.items():
                if v != rs_res[f]:
                    divergences += 1
                    problems.append(
                        f"{family} {size} seed={seed} {label} {f}: "
                        f"python={v} rust={rs_res[f]}")
            is_ideal = answer == ideal
            if rs_res["verdict"] == 1.0 and not is_ideal:
                false_pass += 1
                problems.append(f"FALSE PASS {family} seed={seed} {label}")
            if is_ideal and rs_res["verdict"] != 1.0:
                invariant_breaks += 1
                problems.append(f"ideal not passing {family} seed={seed}")
            if rs_res["relative_score"] == 1.0 and not rs_res["exact_ideal"]:
                invariant_breaks += 1
                problems.append(f"full relative non-ideal {label}")
            if not (0.0 <= rs_res["relative_score"] <= 1.0) \
                    or rs_res["penalty"] < 0:
                invariant_breaks += 1
                problems.append(f"score range break {label}: {rs_res}")
            if label.startswith("mutant"):
                chain_scores.append(
                    (int(label[6:]), rs_res["content_error_rate"],
                     rs_res["relative_score"]))
            # Random valid profile on a subset: invariants must hold.
            if RNG.random() < 0.25:
                profile_cases += 1
                prof = random_profile()
                rp = run_rust(["score"], stdin_text=json.dumps(
                    {"task": rs_task, "answer": answer, "profile": prof}))
                if rp["verdict"] != rs_res["verdict"] \
                        or rp["exact_ideal"] != rs_res["exact_ideal"] \
                        or rp["penalty"] < 0 \
                        or not (0.0 <= rp["relative_score"] <= 1.0) \
                        or (rp["relative_score"] == 1.0
                            and not rp["exact_ideal"]):
                    invariant_breaks += 1
                    problems.append(
                        f"profile invariant break {label} {prof}: {rp}")
        chain_scores.sort()
        for (k1, e1, s1), (k2, e2, s2) in zip(chain_scores,
                                              chain_scores[1:]):
            mono_checks += 1
            if e2 < e1 - 1e-12 or s2 > s1 + 1e-12:
                mono_breaks += 1
                problems.append(
                    f"monotonicity break {family} seed={seed} "
                    f"k{k1}->k{k2}: err {e1}->{e2} score {s1}->{s2}")
    print(f"tasks={tasks_done} cases={cases} profile_cases={profile_cases} gate_skipped={gate_skipped}")
    print(f"divergences={divergences} false_pass={false_pass} "
          f"invariant_breaks={invariant_breaks}")
    print(f"monotonicity_checks={mono_checks} breaks={mono_breaks}")
    for p in problems[:20]:
        print("PROBLEM:", p)
    ok = not (divergences or false_pass or invariant_breaks or mono_breaks)
    print("FUZZ DIFFERENTIAL PASS" if ok else "FUZZ DIFFERENTIAL FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
