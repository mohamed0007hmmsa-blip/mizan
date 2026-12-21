#!/usr/bin/env python3
"""Larger Mercury measurement on rebuild-8 (Worker A, 2026-12-12).

Adapted from runs/mercury_rebuilt_rebuild8_run.py (that file untouched).
Set: research/live-run-preparation-round8.md §9 / prompts-round8.json.
DISCREPANCY vs the coordinator summary ("21 calls, 11 variant pairs"):
the prep files define a MAXIMUM of 21 calls = 11 originals (core
WRITE 301/304/319 + READ 301, ladder 414/412/480, conditional
401/407 band A, conditional 501/502 band E) + 10 variants run
(1455 prepared but never run; 455 is not a ladder task; 475/1475
never called). 11 variant pairs are prepared, 10 are run.
Stopping rule (prep §8, pre-registered): fixed sweep B/C/D;
band A iff band B 0/2 solved; band E iff band D >=1/2 solved;
variants only for originals actually run. Skipped items are
recorded as not-run rows with null scores.

Prompts are REGENERATED from the current rebuild-8 engine (never
the stale prompts-round8.json text; READ example changed in
rebuild-7: no TASK/SEED lines). Task identity is verified against
the prep records before any call; a mismatch aborts before sending.

Confirmed-only policy: confirmed iff unique AND effective
uniqueness method in {exhaustive, propagation}. For variants the
raw uniqueness_method is "variant-of-<id>"; the effective method
is the build_variant uniqueness re-check method. Unconfirmed items
run only as labeled secondary diagnostics, never in headline.

Leak check before sending: WRITE/variant prompts must contain no
ideal row, no canonical description line, no real TASK id, no
"SEED", no standalone seed number. READ shows the drawing by
design; its leak check is: no ideal description / RULE line, no
TASK id, no SEED/TASK line.
Scoring: engine (verify_answer/verify_read) AND independent
re-implementation (own grid parser + engine.rules.check_rules;
own READ strip/normalise/parse comparison). score_agreement on
every row (null + reason when no comparable scores).
One retry max per call, only on error/empty reply, recorded.
No mock data. Failed calls are error rows with null scores.
"""
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
from integrity_seal import append_sealed_row

sys.path.insert(0, "/home/hatch/workspace/symbol-intelligence-2")
sys.path.insert(0, "/home/hatch/workspace/symbol-intelligence-2/research")

from engine.drawing import generate_task
from engine import textgen, verify
from engine.blocks import Block, Drawing
from engine.rules import check_rules, contentful_rules_satisfied, rule_identity
from shortcut_variant import build_variant

HELPER = "/home/hatch/workspace/custom-connectors/custom.inceptionlabs/bin/inception_chat.py"
MODEL = "mercury-3"
STAMP = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
OUT = f"/home/hatch/workspace/symbol-intelligence-2/runs/mercury-larger-rebuild8-{STAMP}.jsonl"
CONFIRMED_METHODS = {"exhaustive", "propagation"}
DRY = "--dry-run" in sys.argv

# Prep records (live-run-preparation-round8.md §2/§9): seed -> dict
PREP = {
    301: dict(size=5, shape="irregular", unique=True, method="exhaustive", rules=14, filled=6, band="B", gain=0.786,
              task_id="T0000012d-irregular-adjacency_ban-adjacency_require-count-equal_division-position-tiling-U"),
    304: dict(size=5, shape="diagonal", unique=True, method="exhaustive", rules=19, filled=7, band="C", gain=0.895,
              task_id="T00000130-diagonal-adjacency_require-count-exclusion-tiling-U"),
    319: dict(size=7, shape="rectangle_solid", unique=True, method="exhaustive", rules=22, filled=12, band="D", gain=0.909,
              task_id="T0000013f-rectangle_solid-adjacency_ban-adjacency_require-count-exclusion-position-symmetry-tiling-U"),
    414: dict(size=5, shape="l_shape", unique=True, method="exhaustive", rules=9, filled=6, band="B", gain=0.778,
              task_id="T0000019e-l_shape-adjacency_require-count-exclusion-percentage-position-symmetry-tiling-U"),
    412: dict(size=5, shape="diagonal", unique=True, method="exhaustive", rules=17, filled=9, band="C", gain=0.882,
              task_id="T0000019c-diagonal-adjacency_ban-adjacency_require-count-exclusion-percentage-position-symmetry-tiling-U"),
    480: dict(size=7, shape="diagonal", unique=True, method="exhaustive", rules=22, filled=7, band="D", gain=0.773,
              task_id="T000001e0-diagonal-adjacency_require-count-exclusion-position-tiling-U"),
    401: dict(size=5, shape="rectangle_hollow", unique=True, method="exhaustive", rules=8, filled=10, band="A", gain=0.500,
              task_id="T00000191-rectangle_hollow-adjacency_require-count-equal_division-position-symmetry-tiling-U"),
    407: dict(size=5, shape="rectangle_hollow", unique=False, method="unproven", rules=8, filled=8, band="A", gain=0.625,
              task_id="T00000197-rectangle_hollow-adjacency_ban-adjacency_require-equal_division-percentage-position-tiling-N"),
    501: dict(size=9, shape="line", unique=False, method="unproven", rules=5, filled=6, band="E", gain=0.600,
              task_id="T000001f5-line-adjacency_ban-equal_division-percentage-position-symmetry-N"),
    502: dict(size=9, shape="l_shape", unique=False, method="unproven", rules=6, filled=10, band="E", gain=0.833,
              task_id="T000001f6-l_shape-adjacency_ban-adjacency_require-count-exclusion-tiling-N"),
}
CORE = [301, 304, 319]          # WRITE, then READ 301
SWEEP = [414, 412, 480]
BAND_A = [401, 407]
BAND_E = [501, 502]
ALL_ORIGINALS = CORE + SWEEP + BAND_A + BAND_E


def is_confirmed(unique, method):
    return bool(unique) and method in CONFIRMED_METHODS


def identity_check(task, seed, prep, effective_method=None):
    got = dict(size=task.width, shape=task.shape_kind, unique=task.unique,
               method=effective_method or task.uniqueness_method,
               rules=len(task.rules), filled=len(task.ideal.filled_cells()),
               task_id=task.task_id)
    mism = []
    for k in ("size", "shape", "unique", "rules", "filled"):
        if got[k] != prep[k]:
            mism.append(f"{k}: prep={prep[k]} got={got[k]}")
    # method: variant recheck may say not-unique where prep original says unproven
    if got["method"] != prep["method"]:
        if not (prep["method"] == "unproven" and got["method"] in ("unproven", "not-unique")):
            mism.append(f"method: prep={prep['method']} got={got['method']}")
    if seed in PREP and got["task_id"] != prep["task_id"]:
        mism.append(f"task_id: prep={prep['task_id']} got={got['task_id']}")
    return got, mism


def leak_check_write(prompt, task):
    hits = []
    for row in verify.format_drawing(task.ideal):
        if row in prompt:
            hits.append(f"ideal row leaked: {row!r}")
    for ln in textgen.describe(task).splitlines():
        if ln and ln in prompt and ln != "END":
            hits.append(f"canonical line leaked: {ln!r}")
    if task.task_id in prompt:
        hits.append("real TASK id in prompt")
    if "SEED" in prompt or "TASK " in prompt:
        hits.append("SEED/TASK token in prompt")
    if re.search(rf"\b{task.seed}\b", prompt):
        hits.append(f"standalone seed number {task.seed} in prompt")
    return {"leaked": bool(hits), "hits": hits,
            "scope": "no ideal rows/cells, no canonical lines, no TASK id, no SEED, no seed number"}


def leak_check_read(prompt, task):
    hits = []
    desc = textgen.describe(task)
    if desc in prompt:
        hits.append("ideal description leaked into READ prompt")
    for ln in desc.splitlines():
        if ln.startswith("RULE ") and ln in prompt:
            hits.append(f"ideal RULE line leaked: {ln!r}")
    if task.task_id in prompt:
        hits.append("real TASK id in prompt")
    if "SEED" in prompt or "TASK " in prompt:
        hits.append("SEED/TASK token in prompt")
    if re.search(rf"\b{task.seed}\b", prompt):
        hits.append(f"standalone seed number {task.seed} in prompt")
    return {"leaked": bool(hits), "hits": hits,
            "scope": "drawing shown by design; no ideal description/RULE lines, no TASK id, no SEED, no seed number"}


def call_mercury(prompt):
    attempts = []
    for attempt in (1, 2):
        t0 = time.time()
        try:
            r = subprocess.run(
                [sys.executable, HELPER, "--model", MODEL, "--prompt", prompt,
                 "--max-tokens", "65536", "--timeout", "600"],
                capture_output=True, text=True, timeout=650)
            dt = round(time.time() - t0, 1)
            try:
                out = json.loads(r.stdout) if r.stdout.strip() else {}
            except Exception:
                out = {"error": f"unparseable helper stdout: {r.stdout[:500]!r}"}
            out["_elapsed_s"] = dt
            out["_stderr"] = r.stderr[-500:] if r.stderr else ""
            out["_returncode"] = r.returncode
        except Exception as e:
            out = {"error": f"helper exception: {e}", "_elapsed_s": round(time.time() - t0, 1)}
        attempts.append(out)
        if not out.get("error") and out.get("text"):
            break
        print(f"  attempt {attempt} failed: {out.get('error')!r} elapsed={out['_elapsed_s']}s", flush=True)
    return attempts


def extract_grid(reply, width, height):
    lines = [ln.strip() for ln in reply.splitlines()]
    cell_re = re.compile(r"^([A-Za-z]+=[^\s,]+|\.)(\s*,\s*([A-Za-z]+=[^\s,]+|\.))*$")
    for i in range(len(lines) - height + 1):
        block = lines[i:i + height]
        norm = [",".join(c.strip() for c in ln.split(",")) for ln in block]
        if all(cell_re.match(ln) and len(ln.split(",")) == width for ln in norm):
            return "\n".join(norm), i
    return None, None


def independent_write(task, grid):
    """Own parser + engine.rules.check_rules; no verify_answer."""
    if grid is None:
        return 0.0, 0.0, {"parse": "no parseable grid", "rules_satisfied": None,
                           "contentful_rules_satisfied": None, "cells_matching_ideal": None}
    blocks, form_issues = [], []
    rows = grid.splitlines()
    for y, row in enumerate(rows):
        for x, cell in enumerate(row.split(",")):
            cell = cell.strip()
            if cell == ".":
                continue
            color, _, symbol = cell.partition("=")
            if color not in task.allowed_colors:
                form_issues.append(f"({x},{y}) colour {color!r} not allowed")
            if task.symbol_mode == "constrained" and symbol not in task.allowed_symbols:
                form_issues.append(f"({x},{y}) symbol {symbol!r} not allowed")
            blocks.append(Block(x=x, y=y, color=color, symbol=symbol))
    drawing = Drawing.from_cells(task.width, task.height, blocks)
    results = check_rules(list(task.rules), drawing)
    sat = sum(1 for r in results if r.satisfied)
    contentful = contentful_rules_satisfied(list(task.rules), drawing)
    # contentful_rules_satisfied may return int or (k,n); normalise
    if isinstance(contentful, (tuple, list)):
        contentful = contentful[0]
    match = sum(1 for y in range(task.height) for x in range(task.width)
                if drawing.at(x, y) == task.ideal.at(x, y))
    all_sat = sat == len(results) and not form_issues
    verdict = 1.0 if all_sat and not (task.unique and drawing != task.ideal) else 0.0
    if all_sat and verdict == 1.0:
        ref = len(task.ideal.filled_cells())
        score = min(1.0, ref / len(blocks)) if blocks else (1.0 if ref == 0 else 0.0)
    else:
        score = 0.0
    ev = {"rules_satisfied": f"{sat}/{len(results)}",
          "contentful_rules_satisfied": f"{contentful}/{len(results)}",
          "cells_matching_ideal": f"{match}/{task.width*task.height}",
          "all_rules_satisfied": bool(sat == len(results)),
          "form_issues": form_issues,
          "failed_rule_kinds": [task.rules[i].kind for i, r in enumerate(results) if not r.satisfied],
          "n_filled": len(blocks)}
    return score, verdict, ev


def independent_read(task, text):
    """Own strip/normalise/compare; parse fallback via textgen parser."""
    def strip_ts(t):
        return "\n".join(ln for ln in t.splitlines()
                         if not ln.strip().startswith(("TASK ", "SEED ")))
    def norm(t):
        return "\n".join(" ".join(ln.split()) for ln in t.splitlines() if ln.split())
    ideal_norm = norm(strip_ts(textgen.describe(task)))
    model_norm = norm(strip_ts(text))
    correct, how = False, None
    if model_norm == ideal_norm:
        correct, how = True, "exact normalised match (TASK/SEED stripped)"
    else:
        try:
            parsed = textgen.parse_description(strip_ts(text))
            if parsed.ideal == task.ideal and \
               sorted(rule_identity(r) for r in parsed.rules) == sorted(rule_identity(r) for r in task.rules):
                correct, how = True, "parses to same drawing + same rule identities"
        except Exception as e:
            how = f"parse failed: {e}"
    score = min(1.0, len(ideal_norm) / len(model_norm)) if correct and model_norm else 0.0
    return score, {"correct": correct, "how": how,
                   "reference_length": len(ideal_norm), "model_length": len(model_norm)}


def base_rec(kind, task, seed, band, effective_method, prep, pair=None):
    confirmed = is_confirmed(task.unique, effective_method)
    rec = {"kind": kind, "seed": seed, "size": [task.width, task.height],
           "shape": task.shape_kind, "band": band,
           "task_id": task.task_id, "unique": task.unique,
           "uniqueness_method": task.uniqueness_method,
           "effective_uniqueness_method": effective_method,
           "uniqueness_detail": task.uniqueness_detail,
           "confirmed_for_headline": confirmed,
           "headline_or_secondary": "headline" if confirmed else "secondary_diagnostic_only",
           "rules_count": len(task.rules),
           "rules": [{"kind": r.kind, "params": dict(r.params)} for r in task.rules],
           "prep_gain_round8": prep["gain"] if prep else None,
           "engine_build": "rebuild-8", "model": MODEL,
           "ideal_rows": list(verify.format_drawing(task.ideal)),
           "ideal_description": textgen.describe(task)}
    if pair:
        rec["pair"] = pair
    return rec


def finish_write(rec, task, prompt):
    rec["prompt"] = prompt
    rec["leak_check"] = leak_check_write(prompt, task)
    print(f"{rec['kind']} seed={rec['seed']} {task.width}x{task.height} {task.shape_kind} "
          f"unique={task.unique} eff_method={rec['effective_uniqueness_method']} "
          f"confirmed={rec['confirmed_for_headline']} leak={rec['leak_check']['leaked']}", flush=True)
    if DRY:
        rec.update(engine_score=None, my_score=None, score_agreement=None,
                   score_agreement_reason="dry run: model not called")
        return rec
    if rec["leak_check"]["leaked"]:
        rec.update(error="PROMPT LEAKED — NOT SENT", engine_score=None, my_score=None,
                   score_agreement=None,
                   score_agreement_reason="no comparable scores: prompt leaked, model never called")
        return rec
    attempts = call_mercury(prompt)
    rec["attempts"] = attempts
    rec["retries"] = len(attempts) - 1
    resp = attempts[-1]
    rec["raw_response"] = resp
    text = resp.get("text", "") if isinstance(resp, dict) else ""
    rec["reply_verbatim"] = text
    rec["usage"] = resp.get("usage")
    rec["finish_reason"] = resp.get("finish_reason")
    if resp.get("error") or not text:
        rec.update(error=resp.get("error", "empty reply"), engine_score=None, my_score=None,
                   engine_verdict=None, my_verdict=None, score_agreement=None,
                   score_agreement_reason="no comparable scores: model call failed or reply empty after retry")
        return rec
    grid, at = extract_grid(text, task.width, task.height)
    rec["extracted_grid"] = grid
    rec["extracted_at_line"] = at
    res = verify.verify_answer(task, grid if grid is not None else text)
    rec["engine_result"] = res.to_dict()
    rec["engine_score"] = res.result
    rec["engine_verdict"] = res.verdict
    my_score, my_verdict, ev = independent_write(task, grid)
    rec["my_score"] = my_score
    rec["my_verdict"] = my_verdict
    rec["my_evaluation"] = ev
    rec["score_agreement"] = bool(my_score == res.result and my_verdict == res.verdict)
    if not rec["score_agreement"]:
        rec["score_agreement_reason"] = (f"engine result={res.result} verdict={res.verdict} "
                                         f"vs independent score={my_score} verdict={my_verdict}")
    print(f"  -> engine={res.result} verdict={res.verdict} mine={my_score}/{my_verdict} "
          f"agree={rec['score_agreement']} usage={rec['usage']}", flush=True)
    return rec


def write_prompt(task):
    return ("You are solving a drawing task. No internet, no tools, no search. "
            "Think as long as you need, then answer with ONLY the drawing: "
            f"{task.height} lines, each with {task.width} cells separated by commas. "
            "Each cell is colour=symbol (for example red=*), or . for an empty cell. "
            "No explanation, no extra text, just the drawing.\n\n" + textgen.prompt(task))


def run_read(task):
    prep = PREP[301]
    rec = base_rec("READ", task, 301, prep["band"], task.uniqueness_method, prep)
    prompt = ("You are solving a reading task. No internet, no tools, no search. "
              "Think as long as you need. Describe the drawing below with the SHORTEST "
              "correct text that states the shape and its general rules. "
              "No explanation, no extra text, just the description.\n\n"
              + textgen.read_prompt(task))
    rec["prompt"] = prompt
    rec["leak_check"] = leak_check_read(prompt, task)
    print(f"READ seed=301 confirmed={rec['confirmed_for_headline']} leak={rec['leak_check']['leaked']}", flush=True)
    if DRY:
        rec.update(engine_score=None, my_score=None, score_agreement=None,
                   score_agreement_reason="dry run: model not called")
        return rec
    if rec["leak_check"]["leaked"]:
        rec.update(error="PROMPT LEAKED — NOT SENT", engine_score=None, my_score=None,
                   score_agreement=None,
                   score_agreement_reason="no comparable scores: prompt leaked, model never called")
        return rec
    attempts = call_mercury(prompt)
    rec["attempts"] = attempts
    rec["retries"] = len(attempts) - 1
    resp = attempts[-1]
    rec["raw_response"] = resp
    text = resp.get("text", "") if isinstance(resp, dict) else ""
    rec["reply_verbatim"] = text
    rec["usage"] = resp.get("usage")
    rec["finish_reason"] = resp.get("finish_reason")
    if resp.get("error") or not text:
        rec.update(error=resp.get("error", "empty reply"), engine_score=None, my_score=None,
                   score_agreement=None,
                   score_agreement_reason="no comparable scores: model call failed or reply empty after retry")
        return rec
    res = verify.verify_read(task, text)
    rec["engine_result"] = res.to_dict()
    rec["engine_score"] = res.result
    rec["engine_verdict"] = 1.0 if res.correct else 0.0
    my_score, ev = independent_read(task, text)
    rec["my_score"] = my_score
    rec["my_verdict"] = 1.0 if ev["correct"] else 0.0
    rec["my_evaluation"] = ev
    rec["score_agreement"] = bool(my_score == res.result and rec["my_verdict"] == rec["engine_verdict"])
    print(f"  -> READ engine={res.result} mine={my_score} agree={rec['score_agreement']} usage={rec['usage']}", flush=True)
    return rec


def main():
    print(f"OUT={OUT} DRY={DRY}", flush=True)
    # Generate + identity-verify ALL originals and variants first.
    tasks, variants, mismatches = {}, {}, []
    for seed in ALL_ORIGINALS:
        p = PREP[seed]
        t = generate_task(seed=seed, width=p["size"], height=p["size"])
        tasks[seed] = t
        got, mism = identity_check(t, seed, p)
        print(f"identity WRITE {seed}: {got} mismatches={mism}", flush=True)
        mismatches += [f"{seed}: {m}" for m in mism]
    for seed in ALL_ORIGINALS:
        v, rep = build_variant(tasks[seed], seed + 1000)
        eff = rep["uniqueness_recheck"]["method"]
        variants[seed] = (v, rep, eff)
        got, mism = identity_check(v, seed + 1000, PREP[seed], effective_method=eff)
        print(f"identity VARIANT {seed+1000} (of {seed}): {got} recheck={rep['uniqueness_recheck']} mismatches={mism}", flush=True)
        mismatches += [f"variant {seed+1000}: {m}" for m in mism]
    # Prompt freshness vs stale prep file (record only, never reuse)
    try:
        stale = json.load(open("/home/hatch/workspace/symbol-intelligence-2/research/prompts-round8.json"))
        for seed in ALL_ORIGINALS:
            fresh = write_prompt(tasks[seed])
            print(f"prompt WRITE-{seed} identical_to_stale_prep={fresh == stale.get(f'WRITE-{seed}')}", flush=True)
        v301 = variants[301][0]
        print(f"prompt VARIANT-1301 identical_to_stale_prep={write_prompt(v301) == stale.get('WRITE-VARIANT-1301')}", flush=True)
    except Exception as e:
        print(f"stale-prompt comparison failed: {e}", flush=True)
    if mismatches:
        print("IDENTITY MISMATCHES — ABORTING BEFORE ANY CALL:", mismatches, flush=True)
        sys.exit(2)

    records = []
    def emit(rec):
        records.append(rec)
        if not DRY:
            append_sealed_row(OUT, rec)  # at-write auto-seal
        return rec

    solved = {}   # seed -> verdict (originals)
    run_seeds = []
    for seed in CORE:
        rec = emit(finish_write(base_rec("WRITE", tasks[seed], seed, PREP[seed]["band"],
                                         tasks[seed].uniqueness_method, PREP[seed]),
                                tasks[seed], write_prompt(tasks[seed])))
        solved[seed] = rec.get("engine_verdict")
        run_seeds.append(seed)
    emit(run_read(tasks[301]))
    for seed in SWEEP:
        rec = emit(finish_write(base_rec("WRITE", tasks[seed], seed, PREP[seed]["band"],
                                         tasks[seed].uniqueness_method, PREP[seed]),
                                tasks[seed], write_prompt(tasks[seed])))
        solved[seed] = rec.get("engine_verdict")
        run_seeds.append(seed)

    band_b = [solved.get(301), solved.get(414)]
    band_d = [solved.get(319), solved.get(480)]
    # In dry-run verdicts are None; treat conditionals as run for leak verification.
    run_a = DRY or all(v == 0.0 for v in band_b)
    run_e = DRY or any(v == 1.0 for v in band_d)
    print(f"stopping rule: band B verdicts={band_b} run_A={run_a}; band D verdicts={band_d} run_E={run_e}", flush=True)
    for seed, do_run, why in [(s, run_a, "band A runs only if band B 0/2 solved") for s in BAND_A] + \
                             [(s, run_e, "band E runs only if band D >=1/2 solved") for s in BAND_E]:
        if do_run:
            rec = emit(finish_write(base_rec("WRITE", tasks[seed], seed, PREP[seed]["band"],
                                             tasks[seed].uniqueness_method, PREP[seed]),
                                    tasks[seed], write_prompt(tasks[seed])))
            solved[seed] = rec.get("engine_verdict")
            run_seeds.append(seed)
        else:
            rec = base_rec("WRITE", tasks[seed], seed, PREP[seed]["band"],
                           tasks[seed].uniqueness_method, PREP[seed])
            rec.update(prompt=write_prompt(tasks[seed]),
                       leak_check=leak_check_write(write_prompt(tasks[seed]), tasks[seed]),
                       not_run=True, error=f"NOT RUN per pre-registered stopping rule ({why}); "
                                           f"band B={band_b} band D={band_d}",
                       engine_score=None, my_score=None, engine_verdict=None, my_verdict=None,
                       score_agreement=None,
                       score_agreement_reason="no comparable scores: item not run per stopping rule")
            emit(rec)
            print(f"WRITE seed={seed} NOT RUN (stopping rule)", flush=True)

    for seed in ALL_ORIGINALS:
        v, rep, eff = variants[seed]
        pair = {"original_seed": seed, "variant_seed": seed + 1000, "sigma": rep["sigma"],
                "uniqueness_recheck": rep["uniqueness_recheck"]}
        if seed in run_seeds:
            emit(finish_write(base_rec("WRITE-VARIANT", v, seed + 1000, PREP[seed]["band"], eff,
                                       PREP[seed], pair=pair), v, write_prompt(v)))
        else:
            rec = base_rec("WRITE-VARIANT", v, seed + 1000, PREP[seed]["band"], eff, PREP[seed], pair=pair)
            rec.update(prompt=write_prompt(v), leak_check=leak_check_write(write_prompt(v), v),
                       not_run=True, error="NOT RUN: original not run per stopping rule",
                       engine_score=None, my_score=None, engine_verdict=None, my_verdict=None,
                       score_agreement=None,
                       score_agreement_reason="no comparable scores: item not run per stopping rule")
            emit(rec)
            print(f"WRITE-VARIANT seed={seed+1000} NOT RUN (original not run)", flush=True)

    print("DONE", OUT if not DRY else "(dry run, no file)")
    for r in records:
        print(r["kind"], r["seed"], r["band"], "confirmed" if r["confirmed_for_headline"] else "SECONDARY",
              "engine=", r.get("engine_score"), "verdict=", r.get("engine_verdict"),
              "mine=", r.get("my_score"), "agree=", r.get("score_agreement"),
              "leak=", r["leak_check"]["leaked"], "err=", r.get("error"))


if __name__ == "__main__":
    main()
