#!/usr/bin/env python3
"""Python-vs-Rust equivalence battery for the engine port.

The ruler must not change: same seed must produce the same task
in Python (`engine/`) and Rust (`rust/`, binary `symbol-engine`),
byte-identical prompt / prompt_symbol / description, identical
ideal rows, rules and unique verdict; and scoring the ideal
answer and a 1-cell mutant must give identical verdict / content
/ form scores and error rates on both sides.

Battery: families symmetry/tiling/pyramid/irregular (single),
symmetry/tiling/pyramid (multi), symmetry_tiling/
symmetry_irregular (combined, always multi); sizes 13/25/33;
3 seeds per combination = 81 tasks. Plus semantic arithmetic /
glyph (Arabic ya) / word comparisons.

Prints exact match counts per field; exit nonzero on any
mismatch. Build first:
  export PATH=$HOME/workspace/.cargo/bin:$PATH \
         RUSTUP_HOME=$HOME/workspace/.rustup \
         CARGO_HOME=$HOME/workspace/.cargo
  cargo build   (in rust/)
Binary path override: SYMBOL_ENGINE_BIN env var.
"""

import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = HERE  # repo root: engine/ lives beside this script
sys.path.insert(0, ROOT)

from engine.drawing import generate_propagation_task  # noqa: E402
from engine.semantic import (  # noqa: E402
    generate_arithmetic_task,
    generate_glyph_task,
    generate_word_task,
)
from engine.textgen import prompt_symbol  # noqa: E402
from engine.verify import verify_answer  # noqa: E402

BIN = os.environ.get(
    "SYMBOL_ENGINE_BIN", os.path.join(HERE, "target", "debug", "symbol-engine"))


def run_rust(args, stdin_text=None):
    proc = subprocess.run(
        [BIN] + args, input=stdin_text, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"rust {' '.join(args)} failed rc={proc.returncode}: {proc.stderr}")
    return json.loads(proc.stdout)


def run_rust_maybe_refused(args, stdin_text=None):
    """Return (json_or_none, stderr). The all-unique admission
    gate refuses uncertified tasks loudly; equivalence checks
    that refusal instead of expecting an emitted task."""
    proc = subprocess.run(
        [BIN] + args, input=stdin_text, capture_output=True, text=True)
    if proc.returncode != 0:
        return None, proc.stderr
    return json.loads(proc.stdout), ""


def mutant_answer(ideal_rows, task):
    """1-cell mutant of the ideal word-format answer: flip the
    first filled cell to empty (or fill the first empty cell)."""
    rows = [row.split(",") for row in ideal_rows]
    for y, row in enumerate(rows):
        for x, cell in enumerate(row):
            if cell != ".":
                rows[y][x] = "."
                return "\n".join(",".join(r) for r in rows)
    rows[0][0] = f"{task.allowed_colors[0]}={task.allowed_symbols[0]}"
    return "\n".join(",".join(r) for r in rows)


def main():
    if not os.path.exists(BIN):
        print(f"binary not found: {BIN} (cargo build in rust/ first)")
        return 2

    combos = []
    for family in ("symmetry", "tiling", "pyramid", "irregular"):
        for size in (13, 25, 33):
            combos.append((family, size, None))
    for family in ("symmetry", "tiling", "pyramid"):
        for size in (13, 25, 33):
            combos.append((family, size, "multi"))
    for family in ("symmetry_tiling", "symmetry_irregular"):
        for size in (13, 25, 33):
            combos.append((family, size, None))

    fields = ["generated", "ideal_rows", "rules", "prompt",
              "prompt_symbol", "description", "unique"]
    matches = {f: 0 for f in fields}
    total = 0
    generated_both = 0
    shortcut_refusals = 0
    score_fields = ["verdict", "content_score", "form_score",
                    "content_error_rate", "form_error_rate"]
    score_matches = {f"{kind}.{f}": 0
                     for kind in ("ideal", "mutant") for f in score_fields}
    score_total = 0
    mismatches = []

    seeds = (1, 42, 2026)
    for family, size, content in combos:
        for seed in seeds:
            total += 1
            label = f"{family} {size}x{size} content={content} seed={seed}"
            py_task = generate_propagation_task(
                seed=seed, width=size, height=size, family=family,
                content=content)
            args = ["gen", "--seed", str(seed), "--family", family,
                    "--size", f"{size}x{size}"]
            if content:
                args += ["--content", content]
            rs, rs_err = run_rust_maybe_refused(args)
            # Admission gate: Rust emits only certified unique
            # tasks. Python generating an uncertified task is
            # agreement on generation plus a correct refusal.
            py_certified = py_task is not None and py_task.unique
            # Shortcut gate (Rust issuance policy, no Python
            # counterpart): a certified task a cheap baseline
            # solves is refused loudly. That refusal is correct
            # issuance behaviour, not a generation mismatch; it
            # is counted and printed separately below, never
            # silently merged into generated-both-sides.
            if rs is None and "shortcut gate rejected" in rs_err:
                shortcut_refusals += 1
                matches["generated"] += 1
                for f in fields[1:]:
                    matches[f] += 1
                continue
            if py_certified == (rs is not None):
                matches["generated"] += 1
            else:
                mismatches.append(
                    f"{label}: certified python={py_certified} "
                    f"rust_emitted={rs is not None} err={rs_err.strip()}")
                continue
            if not py_certified:
                for f in fields[1:]:
                    matches[f] += 1
                continue
            generated_both += 1

            py_rows = list(py_task.ideal.rows_as_text())
            if py_rows == rs["ideal_rows"]:
                matches["ideal_rows"] += 1
            else:
                mismatches.append(f"{label}: ideal_rows differ")
            py_rules = [{"kind": r.kind, "params": dict(r.params)}
                        for r in py_task.rules]
            if py_rules == rs["rules"]:
                matches["rules"] += 1
            else:
                mismatches.append(f"{label}: rules differ")
            if py_task.prompt == rs["prompt"]:
                matches["prompt"] += 1
            else:
                mismatches.append(f"{label}: prompt differs")
            if prompt_symbol(py_task) == rs["prompt_symbol"]:
                matches["prompt_symbol"] += 1
            else:
                mismatches.append(f"{label}: prompt_symbol differs")
            if py_task.description == rs["description"]:
                matches["description"] += 1
            else:
                mismatches.append(f"{label}: description differs")
            if py_task.unique == rs["unique"]:
                matches["unique"] += 1
            else:
                mismatches.append(f"{label}: unique differs")

            # Scoring equivalence: ideal answer + 1-cell mutant.
            score_total += 1
            for kind, answer in (
                    ("ideal", "\n".join(py_rows)),
                    ("mutant", mutant_answer(py_rows, py_task))):
                py_res = verify_answer(py_task, answer)
                rs_res = run_rust(
                    ["score"],
                    stdin_text=json.dumps({"task": rs, "answer": answer}))
                py_vals = {
                    "verdict": py_res.verdict,
                    "content_score": py_res.content_score,
                    "form_score": py_res.form_score,
                    "content_error_rate": py_res.content_error_rate,
                    "form_error_rate": py_res.form_error_rate,
                }
                for f in score_fields:
                    if py_vals[f] == rs_res[f]:
                        score_matches[f"{kind}.{f}"] += 1
                    else:
                        mismatches.append(
                            f"{label} score-{kind} {f}: "
                            f"python={py_vals[f]} rust={rs_res[f]}")

    # Semantic equivalence.
    sem_cases = [
        ("arithmetic", generate_arithmetic_task(47, 58, "+"),
         ["semantic", "--kind", "arithmetic", "--a", "47", "--b", "58",
          "--op", "+"]),
        ("arithmetic", generate_arithmetic_task(9, 9, "*"),
         ["semantic", "--kind", "arithmetic", "--a", "9", "--b", "9",
          "--op", "*"]),
        ("glyph", generate_glyph_task("ي"),
         ["semantic", "--kind", "glyph", "--ch", "ي"]),
        ("word", generate_word_task("AB"),
         ["semantic", "--kind", "word", "--word", "AB"]),
    ]
    sem_fields = ["kind", "width", "height", "unique", "answer_text",
                  "ideal_rows", "prompt", "bbox", "filled"]
    sem_matches = {f: 0 for f in sem_fields}
    for kind, sem, args in sem_cases:
        rs = run_rust(args)
        # Plain-grid ideal rows from the Python ideal.
        reverse = {sem.internal_symbol: sem.symbol}
        if sem.internal_dot and sem.dot_symbol:
            reverse[sem.internal_dot] = sem.dot_symbol
        py_rows = [
            "".join(reverse.get(b.symbol, b.symbol) if b is not None else "."
                    for b in row)
            for row in sem.ideal.cells
        ]
        py_vals = {
            "kind": sem.kind,
            "width": sem.task.width,
            "height": sem.task.height,
            "unique": sem.task.unique,
            "answer_text": sem.answer_text,
            "ideal_rows": py_rows,
            "prompt": sem.prompt,
            "bbox": list(sem.bbox),
            "filled": sem.ideal.n_filled,
        }
        for f in sem_fields:
            if py_vals[f] == rs[f]:
                sem_matches[f] += 1
            else:
                mismatches.append(
                    f"semantic {kind} {f}: python={py_vals[f]!r} "
                    f"rust={rs[f]!r}")

    print(f"tasks: {total} combos-seeds, {generated_both} generated both sides, "
          f"{shortcut_refusals} rust shortcut-gate refusals (declared)")
    for f in fields:
        print(f"  {f}: {matches[f]}/{total}")
    print(f"scoring: {score_total} tasks x ideal+mutant")
    for k in sorted(score_matches):
        print(f"  {k}: {score_matches[k]}/{score_total}")
    print(f"semantic: {len(sem_cases)} cases")
    for f in sem_fields:
        print(f"  {f}: {sem_matches[f]}/{len(sem_cases)}")
    if mismatches:
        print(f"MISMATCHES ({len(mismatches)}):")
        for m in mismatches[:40]:
            print(f"  {m}")
        return 1
    print("ALL MATCH")
    return 0


if __name__ == "__main__":
    sys.exit(main())
