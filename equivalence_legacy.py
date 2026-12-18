#!/usr/bin/env python3
"""Python-vs-Rust equivalence battery for the LEGACY generator
path (`generate_task` / `generate_full_task` / `generate_tasks`,
backed by `engine/uniqueness.py` -> `rust/crates/engine-uniqueness/src/uniqueness.rs`).

The ruler must not change: same seed + params must produce the
same task in Python (`engine/`) and Rust (`rust/`), including
task id, ideal rows, rules, description and prompt (compared
in full, which implies hash equality), unique verdict, method,
position fraction and global-only flag. Error cases must raise
with the identical message on both sides.

One field is normalized before comparison:
`uniqueness_detail` embeds elapsed wall-clock seconds
("... in 123 nodes, 0.45s"), which differs between any two
runs of the SAME implementation; the seconds are replaced by
"Xs" and everything else (including node counts) must match
exactly.

Battery: default random tasks, every shape kind at two sizes,
requested rule-kind sets (structural + derivable), symbol
modes, custom palettes, unique_loop off, tight node /
discriminator budgets, degenerate sizes, error requests, and
`generate_tasks` sequences. Build first:
  export PATH=$HOME/workspace/.cargo/bin:$PATH \\
         RUSTUP_HOME=$HOME/workspace/.rustup \\
         CARGO_HOME=$HOME/workspace/.cargo
  cargo build -p engine-cli --example legacy_dump   (in rust/)
Binary path override: LEGACY_DUMP_BIN env var.

Note: the Python side runs the exhaustive uniqueness loop in
pure Python, so this battery takes minutes, not seconds.
"""

import hashlib
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = HERE  # repo root: engine/ lives beside this script
sys.path.insert(0, ROOT)

from engine.drawing import generate_full_task, generate_tasks  # noqa: E402

BIN = os.environ.get(
    "LEGACY_DUMP_BIN",
    os.path.join(HERE, "target", "debug", "examples", "legacy_dump"))

# Each entry: kwargs for generate_full_task, or
# {"tasks": {"n": N, "seed": S, **kwargs}} for generate_tasks.
BATTERY = []
# Defaults: random size/shape/mode/rules from the seed alone.
for _seed in (1, 2, 3, 7, 42):
    BATTERY.append(dict(seed=_seed))
# Every shape kind at two sizes.
for _shape in ("rectangle_solid", "rectangle_hollow", "pyramid", "cross",
               "line", "l_shape", "ring", "irregular", "checker",
               "diagonal"):
    BATTERY.append(dict(seed=101, width=5, height=5, shape_kind=_shape))
    BATTERY.append(dict(seed=202, width=4, height=6, shape_kind=_shape))
# Requested rule-kind sets, modes, palettes, budgets, sizes.
BATTERY += [
    dict(seed=11, width=5, height=5, rule_kinds=["count", "percentage"],
         n_rules=3),
    dict(seed=12, width=5, height=5, rule_kinds=["symmetry", "count"],
         n_rules=3),
    dict(seed=13, width=6, height=4, rule_kinds=["tiling", "count"],
         n_rules=3),
    dict(seed=14, width=5, height=5, shape_kind="pyramid",
         rule_kinds=["construction", "count"], n_rules=3),
    dict(seed=15, width=5, height=5,
         rule_kinds=["equal_division", "count"], n_rules=3),
    dict(seed=16, width=5, height=5,
         rule_kinds=["adjacency_ban", "adjacency_require", "count"],
         n_rules=4),
    dict(seed=17, width=5, height=5,
         rule_kinds=["exclusion", "count", "mixed"], n_rules=4),
    dict(seed=18, width=4, height=4,
         rule_kinds=["position", "count", "exclusion"], n_rules=4),
    dict(seed=19, width=5, height=5, symbol_mode="unconstrained"),
    dict(seed=20, width=5, height=5, symbol_mode="constrained", n_rules=2),
    dict(seed=21, width=3, height=3),
    dict(seed=22, width=6, height=6),
    dict(seed=23, width=8, height=8, shape_kind="irregular"),
    dict(seed=24, width=9, height=7),
    dict(seed=25, width=5, height=5, unique_loop=False),
    dict(seed=26, width=7, height=7, unique_loop=False,
         shape_kind="checker"),
    dict(seed=27, width=5, height=5, colors=["red", "blue"],
         symbols=["*", "#"]),
    dict(seed=28, width=5, height=5,
         colors=["orange", "purple", "black"], symbols=["@", "~", "o"],
         symbol_mode="unconstrained"),
    dict(seed=29, width=5, height=5, node_budget=2000),
    dict(seed=30, width=5, height=5, max_discriminators=3),
    dict(seed=31, width=1, height=5),
    dict(seed=32, width=5, height=1),
    dict(seed=33, width=2, height=3),
    # Error requests: both sides must fail identically.
    dict(seed=41, n_rules=1),
    dict(seed=42, shape_kind="blob"),
    dict(seed=43, width=0, height=5),
    dict(seed=44, width=1, height=2),
    dict(seed=45, rule_kinds=["count", "count"], n_rules=3),
    dict(seed=46, rule_kinds=["construction"], shape_kind="cross",
         n_rules=2),
    dict(seed=47, width=6, height=6, rule_kinds=["count", "position"],
         n_rules=2),
    # generate_tasks sequences.
    {"tasks": dict(n=3, seed=11, width=4, height=4)},
    {"tasks": dict(n=2, seed=99, width=5, height=5,
                   shape_kind="irregular")},
    {"tasks": dict(n=0, seed=5)},
]

TASK_FIELDS = (
    "task_id", "seed", "width", "height", "shape_kind", "symbol_mode",
    "allowed_symbols", "allowed_colors", "rules", "ideal_rows",
    "description", "prompt", "unique", "uniqueness_method",
    "uniqueness_detail", "position_rule_fraction", "global_only_unique",
)

_SECONDS_RE = re.compile(r"\d+\.\d\ds")


def normalize_detail(detail):
    return _SECONDS_RE.sub("Xs", detail)


def python_task_dict(task):
    return {
        "task_id": task.task_id,
        "seed": task.seed,
        "width": task.width,
        "height": task.height,
        "shape_kind": task.shape_kind,
        "symbol_mode": task.symbol_mode,
        "allowed_symbols": list(task.allowed_symbols),
        "allowed_colors": list(task.allowed_colors),
        "rules": [{"kind": r.kind, "params": dict(r.params)}
                  for r in task.rules],
        "ideal_rows": list(task.ideal_drawing.rows_as_text()),
        "description": task.description,
        "prompt": task.prompt,
        "unique": task.unique,
        "uniqueness_method": task.uniqueness_method,
        "uniqueness_detail": normalize_detail(task.uniqueness_detail),
        "position_rule_fraction": task.position_rule_fraction,
        "global_only_unique": task.global_only_unique,
    }


def python_result(spec):
    try:
        if "tasks" in spec:
            kwargs = dict(spec["tasks"])
            n = kwargs.pop("n")
            seed = kwargs.pop("seed", None)
            tasks = generate_tasks(n, seed=seed, **kwargs)
            return {"ok": True,
                    "tasks": [python_task_dict(t) for t in tasks]}
        task = generate_full_task(**spec)
        return {"ok": True, "task": python_task_dict(task)}
    except Exception as exc:  # message must match Rust exactly
        return {"ok": False, "error": str(exc)}


def rust_results(specs):
    stdin_text = "\n".join(json.dumps(s) for s in specs) + "\n"
    proc = subprocess.run([BIN], input=stdin_text,
                          capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"legacy_dump failed rc={proc.returncode}: {proc.stderr}")
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != len(specs):
        raise RuntimeError(
            f"legacy_dump printed {len(lines)} lines for "
            f"{len(specs)} specs")
    results = []
    for line in lines:
        result = json.loads(line)
        if result.get("ok") and "task" in result:
            result["task"]["uniqueness_detail"] = normalize_detail(
                result["task"]["uniqueness_detail"])
        if result.get("ok") and "tasks" in result:
            for task in result["tasks"]:
                task["uniqueness_detail"] = normalize_detail(
                    task["uniqueness_detail"])
        results.append(result)
    return results


def compare_task(py_task, rs_task, label, field_counts, mismatches):
    for field in TASK_FIELDS:
        if py_task[field] == rs_task[field]:
            field_counts[field] += 1
        else:
            mismatches.append(
                f"{label} field {field}:\n  python: {py_task[field]!r}\n"
                f"  rust:   {rs_task[field]!r}")


def main():
    if not os.path.exists(BIN):
        print(f"binary not found: {BIN} "
              f"(cargo build -p engine-cli --example legacy_dump in rust/ first)")
        return 2
    specs = BATTERY
    print(f"battery: {len(specs)} specs; running Rust side...")
    t0 = time.time()
    rs = rust_results(specs)
    print(f"rust side: {time.time() - t0:.1f}s; running Python side "
          f"(exhaustive loop in pure Python, minutes)...")
    field_counts = {f: 0 for f in TASK_FIELDS}
    n_tasks = 0
    n_ok_match = 0
    n_error_match = 0
    mismatches = []
    for i, spec in enumerate(specs):
        t0 = time.time()
        py = python_result(spec)
        label = f"spec[{i}] {spec}"
        if py["ok"] != rs[i]["ok"]:
            mismatches.append(
                f"{label}: ok python={py['ok']} rust={rs[i]['ok']} "
                f"(python error={py.get('error')!r}, "
                f"rust error={rs[i].get('error')!r})")
            print(f"[{i}] MISMATCH ok ({time.time() - t0:.1f}s) {spec}")
            continue
        if not py["ok"]:
            if py["error"] == rs[i]["error"]:
                n_error_match += 1
                print(f"[{i}] error match ({time.time() - t0:.1f}s): "
                      f"{py['error'][:80]}")
            else:
                mismatches.append(
                    f"{label}: error python={py['error']!r} "
                    f"rust={rs[i]['error']!r}")
                print(f"[{i}] MISMATCH error ({time.time() - t0:.1f}s)")
            continue
        n_ok_match += 1
        py_tasks = py["tasks"] if "tasks" in py else [py["task"]]
        rs_tasks = rs[i]["tasks"] if "tasks" in rs[i] else [rs[i]["task"]]
        if len(py_tasks) != len(rs_tasks):
            mismatches.append(
                f"{label}: {len(py_tasks)} python tasks vs "
                f"{len(rs_tasks)} rust tasks")
            continue
        for j, (py_task, rs_task) in enumerate(zip(py_tasks, rs_tasks)):
            n_tasks += 1
            compare_task(py_task, rs_task, f"{label} task[{j}]",
                         field_counts, mismatches)
        digest = hashlib.sha256(
            py_tasks[0]["prompt"].encode()).hexdigest()[:12] \
            if py_tasks else "-"
        print(f"[{i}] ok ({time.time() - t0:.1f}s) "
              f"{py_tasks[0]['task_id'] if py_tasks else '(no tasks)'} "
              f"prompt_sha256={digest}")
    print()
    print(f"specs: {len(specs)}; ok-match {n_ok_match}, "
          f"error-match {n_error_match}, tasks compared {n_tasks}")
    for field in TASK_FIELDS:
        print(f"  {field}: {field_counts[field]}/{n_tasks}")
    if mismatches:
        print(f"\n{len(mismatches)} MISMATCHES:")
        for mismatch in mismatches:
            print(mismatch)
        return 1
    print("ALL MATCH")
    return 0


if __name__ == "__main__":
    sys.exit(main())
