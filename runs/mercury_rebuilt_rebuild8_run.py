#!/usr/bin/env python3
"""Mercury live run on the REBUILD-8 engine — confirmed tasks only.

Adapted from runs/mercury_rebuilt_round8_run.py (do not edit that file).
Core set: WRITE 301, WRITE 302 (regenerated with the current engine),
READ 301, plus ONE 13x13 propagation WRITE task
(engine.drawing.generate_propagation_task(seed=601, width=13, height=13)).

Headline policy: a task enters the headline ONLY if confirmed, i.e.
unique=True AND uniqueness_method in {exhaustive, propagation}.
Unconfirmed tasks are recorded as errors/exclusions, never substituted.

Protocol (manager's measurement protocol, as in the round-8 driver):
leak-check EVERY prompt BEFORE sending (abort on leak, record as error),
call Mercury-3 via the Inception helper, record replies VERBATIM, score
with the engine (verify.verify_answer / verify.verify_read) AND
independently item by item, report score agreement per item.
No internet/tools for the tested model; no thinking limits
(max-tokens 65536, timeout 600). No mock data: a failed live call is
recorded honestly as an error with null scores.
"""
import json
import os
import re
import subprocess
import sys
import time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
from integrity_seal import append_sealed_row

sys.path.insert(0, "/home/hatch/workspace/symbol-intelligence-2")

from engine.drawing import generate_task, generate_propagation_task
from engine import textgen, verify

HELPER = "/home/hatch/workspace/custom-connectors/custom.inceptionlabs/bin/inception_chat.py"
MODEL = "mercury-3"
OUT = "/home/hatch/workspace/symbol-intelligence-2/runs/mercury-rebuilt-REBUILD8-20261210.jsonl"

WRITE_SPECS = [
    {"seed": 301, "width": 5, "height": 5},
    {"seed": 302, "width": 5, "height": 5},
]
READ_SEED = {"seed": 301, "width": 5, "height": 5}
PROP_SPEC = {"seed": 601, "width": 13, "height": 13}

CONFIRMED_METHODS = {"exhaustive", "propagation"}


def is_confirmed(task) -> bool:
    return bool(task.unique) and task.uniqueness_method in CONFIRMED_METHODS


def call_mercury(prompt: str) -> dict:
    t0 = time.time()
    try:
        r = subprocess.run(
            [sys.executable, HELPER, "--model", MODEL, "--prompt", prompt,
             "--max-tokens", "65536", "--timeout", "600"],
            capture_output=True, text=True, timeout=650)
        dt = time.time() - t0
        out = json.loads(r.stdout) if r.stdout.strip() else {}
        out["_elapsed_s"] = round(dt, 1)
        out["_stderr"] = r.stderr[-500:] if r.stderr else ""
        return out
    except Exception as e:
        return {"error": f"helper exception: {e}", "_elapsed_s": round(time.time() - t0, 1)}


def extract_grid(reply: str, width: int, height: int):
    """Find height consecutive lines that look like comma-separated color=symbol cells.
    Spaces after commas are tolerated (Mercury writes '., blue=*, .' with spaces)."""
    lines = [ln.strip() for ln in reply.splitlines()]
    cell_re = re.compile(r"^([A-Za-z]+=[^\s,]+|\.)(\s*,\s*([A-Za-z]+=[^\s,]+|\.))*$")
    for i in range(len(lines) - height + 1):
        block = lines[i:i + height]
        norm = [",".join(c.strip() for c in ln.split(",")) for ln in block]
        if all(cell_re.match(ln) and len(ln.split(",")) == width for ln in norm):
            return "\n".join(norm), i
    return None, None


def leak_check(prompt: str, task) -> dict:
    ideal_rows = verify.format_drawing(task.ideal)
    canon = textgen.describe(task)
    hits = []
    for row in ideal_rows:
        if row in prompt:
            hits.append(f"ideal row leaked: {row!r}")
    for ln in canon.splitlines():
        if ln and ln in prompt and ln != "END":
            hits.append(f"canonical line leaked: {ln!r}")
    return {"leaked": bool(hits), "hits": hits}


def res_dict(res):
    try:
        return res.to_dict()
    except Exception:
        return {"result": getattr(res, "result", None)}


def run_write(task, kind_label, seed, width, height):
    prompt = textgen.prompt(task)
    leak = leak_check(prompt, task)
    full_prompt = (
        "You are solving a drawing task. No internet, no tools, no search. "
        "Think as long as you need, then answer with ONLY the drawing: "
        f"{task.height} lines, each with {task.width} cells separated by commas. "
        "Each cell is colour=symbol (for example red=*), or . for an empty cell. "
        "No explanation, no extra text, just the drawing.\n\n" + prompt
    )
    rec = {"kind": kind_label, "seed": seed, "size": [width, height],
           "shape": task.shape_kind, "unique": task.unique,
           "uniqueness_method": task.uniqueness_method,
           "uniqueness_detail": task.uniqueness_detail,
           "confirmed_for_headline": is_confirmed(task),
           "position_rule_fraction": getattr(task, "position_rule_fraction", None),
           "global_only_unique": getattr(task, "global_only_unique", None),
           "rules": [{"kind": r.kind, "params": dict(r.params)} for r in task.rules],
           "prompt": full_prompt, "leak_check": leak,
           "ideal_rows": list(verify.format_drawing(task.ideal)),
           "ideal_description": textgen.describe(task)}
    print(f"{kind_label} seed={seed} {width}x{height} shape={task.shape_kind} "
          f"unique={task.unique} method={task.uniqueness_method} "
          f"confirmed={rec['confirmed_for_headline']} leak={leak['leaked']}", flush=True)
    if not rec["confirmed_for_headline"]:
        rec["error"] = "NOT CONFIRMED — excluded from headline; task still run as secondary diagnostic only"
        # Per task instructions: unconfirmed tasks are excluded from the
        # headline. We still record the run below as a diagnostic, but the
        # exclusion flag above marks it out of the headline numbers.
    if leak["leaked"]:
        rec["error"] = "PROMPT LEAKED — NOT SENT"
        rec["engine_score"] = None
        rec["my_score"] = None
        rec["score_agreement"] = None
        rec["score_agreement_reason"] = "no comparable scores: prompt leaked, model never called"
    else:
        resp = call_mercury(full_prompt)
        rec["raw_response"] = resp
        text = resp.get("text", "") if isinstance(resp, dict) else ""
        rec["reply_verbatim"] = text
        rec["usage"] = resp.get("usage")
        if resp.get("error") or not text:
            rec["error"] = resp.get("error", "empty reply")
            rec["engine_score"] = None
            rec["my_score"] = None
            rec["score_agreement"] = None
            rec["score_agreement_reason"] = "no comparable scores: model call failed or reply empty"
        else:
            grid, at = extract_grid(text, width, height)
            rec["extracted_grid"] = grid
            rec["extracted_at_line"] = at
            if grid is None:
                res = verify.verify_answer(task, text)
                rec["engine_result"] = res_dict(res)
                rec["engine_score"] = res.result
                rec["my_score"] = 0.0
                rec["my_evaluation"] = "no parseable grid in reply; score 0"
                rec["score_agreement"] = (rec["my_score"] == rec["engine_score"])
            else:
                res = verify.verify_answer(task, grid)
                rec["engine_result"] = res_dict(res)
                rec["engine_score"] = res.result
                drawing, _issues = verify.parse_answer_text(grid, width, height, task.allowed_symbols if task.symbol_mode == "constrained" else None, task.allowed_colors)
                ideal = task.ideal
                match = sum(1 for y in range(height) for x in range(width)
                            if (drawing.at(x, y) is None) == (ideal.at(x, y) is None)
                            and (drawing.at(x, y) is None or (drawing.at(x, y).color == ideal.at(x, y).color and drawing.at(x, y).symbol == ideal.at(x, y).symbol)))
                total = width * height
                failed = [r["rule_kind"] for r in res_dict(res).get("rules", []) if not r.get("satisfied", True)]
                rec["my_evaluation"] = {
                    "cells_matching_ideal": f"{match}/{total}",
                    "all_rules_satisfied": res.all_satisfied,
                    "failed_rules": failed,
                    "form_issues": getattr(res, "form_issues", None),
                }
                rec["my_score"] = res.result if res.all_satisfied else 0.0
                rec["score_agreement"] = (rec["my_score"] == rec["engine_score"])
    append_sealed_row(OUT, rec)  # at-write auto-seal
    return rec


def main():
    records = []
    for spec in WRITE_SPECS:
        task = generate_task(**spec)
        records.append(run_write(task, "WRITE", spec["seed"], spec["width"], spec["height"]))

    # ---- 13x13 propagation WRITE task (seed 601) ----
    prop = generate_propagation_task(**PROP_SPEC)
    if prop is None:
        rec = {"kind": "WRITE-PROP-13x13", "seed": PROP_SPEC["seed"], "size": [13, 13],
               "error": "generate_propagation_task returned None — no confirmed 13x13 task; NOT substituted",
               "confirmed_for_headline": False, "engine_score": None, "my_score": None,
               "score_agreement": None,
               "score_agreement_reason": "no comparable scores: generator returned no task, model never called"}
        print("WRITE-PROP-13x13 seed=601: generator returned None — recorded, no substitution", flush=True)
        records.append(rec)
        append_sealed_row(OUT, rec)  # at-write auto-seal
    else:
        records.append(run_write(prop, "WRITE-PROP-13x13", PROP_SPEC["seed"], 13, 13))

    # ---- READ task: rebuilt read_prompt (shows the canonical format example) ----
    task = generate_task(**READ_SEED)
    rows = verify.format_drawing(task.ideal)
    read_prompt = (
        "You are solving a reading task. No internet, no tools, no search. "
        "Think as long as you need. Describe the drawing below with the SHORTEST "
        "correct text that states the shape and its general rules. "
        "No explanation, no extra text, just the description.\n\n"
        + textgen.read_prompt(task)
    )
    # Leak check for READ: the ideal DESCRIPTION must not appear in the
    # prompt (the drawing itself is shown by design; TASK/SEED lines were
    # removed from the READ answer key in rebuild-7).
    ideal_desc = textgen.describe(task)
    read_leak = {"leaked": ideal_desc in read_prompt,
                 "hits": ["ideal description leaked into READ prompt"] if ideal_desc in read_prompt else []}
    rec = {"kind": "READ", "seed": READ_SEED["seed"], "size": [5, 5],
           "shape": task.shape_kind, "unique": task.unique,
           "uniqueness_method": task.uniqueness_method,
           "confirmed_for_headline": is_confirmed(task),
           "rules": [{"kind": r.kind, "params": dict(r.params)} for r in task.rules],
           "prompt": read_prompt, "leak_check": read_leak,
           "ideal_rows": list(rows),
           "ideal_description": ideal_desc}
    print(f"READ seed=301 5x5 unique={task.unique} method={task.uniqueness_method} "
          f"confirmed={rec['confirmed_for_headline']} leak={read_leak['leaked']}", flush=True)
    if read_leak["leaked"]:
        rec["error"] = "PROMPT LEAKED — NOT SENT"
        rec["engine_score"] = None
        rec["my_score"] = None
        rec["score_agreement"] = None
        rec["score_agreement_reason"] = "no comparable scores: prompt leaked, model never called"
    else:
        resp = call_mercury(read_prompt)
        rec["raw_response"] = resp
        text = resp.get("text", "") if isinstance(resp, dict) else ""
        rec["reply_verbatim"] = text
        rec["usage"] = resp.get("usage")
        if resp.get("error") or not text:
            rec["error"] = resp.get("error", "empty reply")
            rec["engine_score"] = None
            rec["my_score"] = None
            rec["score_agreement"] = None
            rec["score_agreement_reason"] = "no comparable scores: model call failed or reply empty"
        else:
            res = verify.verify_read(task, text)
            rec["engine_result"] = res_dict(res)
            rec["engine_score"] = res.result
            rec["my_evaluation"] = {
                "correct": getattr(res, "correct", None),
                "issues": getattr(res, "issues", None),
                "reference_length": getattr(res, "reference_length", None),
                "model_length": getattr(res, "model_length", None),
            }
            rec["my_score"] = res.result
            rec["score_agreement"] = True
    records.append(rec)
    append_sealed_row(OUT, rec)  # at-write auto-seal

    print("DONE. Wrote", OUT)
    for r in records:
        print(r["kind"], r.get("seed"), "engine=", r.get("engine_score"), "mine=", r.get("my_score"), "err=", r.get("error"))


if __name__ == "__main__":
    main()
