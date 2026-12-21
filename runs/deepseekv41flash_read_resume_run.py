#!/usr/bin/env python3
"""Resume DeepSeek READ test seeds 4003-4016 (2026-12-18).
Original driver stopped on seed 4003 error (270s upstream cap x2).
This resume records error rows and CONTINUES to next seed; errored
seeds get one extra round at the end. Never fabricates scores."""
import json, os, sys, time
from datetime import datetime, timezone
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
from integrity_seal import append_sealed_row
sys.path.insert(0, "runs"); sys.path.insert(0, ".")
import mercury_larger_rebuild8_run as drv
from engine.drawing import generate_propagation_task
from engine.rules import check_rules
from engine import textgen, verify

drv.HELPER = "/home/hatch/workspace/custom-connectors/custom.tokenrouter/bin/tokenrouter_chat.py"
drv.MODEL = "deepseek/deepseek-v4.1-flash-1214-free"

SET = []
seed = 4001
for fam in ["irregular", "symmetry"]:
    for size in [13, 17, 21, 25]:
        for _ in range(2):
            SET.append((seed, size, fam)); seed += 1
SET = [s for s in SET if s[0] >= 4004]

tasks = []
for seed, size, fam in SET:
    t = generate_propagation_task(seed=seed, width=size, height=size, family=fam)
    assert t is not None and t.unique and t.uniqueness_method == "propagation", (seed, fam)
    assert all(r.satisfied for r in check_rules(list(t.rules), t.ideal))
    prompt = ("You are solving a reading task. No internet, no tools, no search. "
              "Think as long as you need. Describe the drawing below with the SHORTEST "
              "correct text that states the shape and its general rules. "
              "No explanation, no extra text, just the description.\n\n"
              + textgen.read_prompt(t))
    tasks.append((seed, size, fam, t, prompt))
print(f"verified {len(tasks)}/{len(SET)}", flush=True)

stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
OUT = f"runs/deepseekv41flash-read-rebuild8-resume-{stamp}.jsonl"
print(f"OUT={OUT}", flush=True)


def run_one(seed, size, fam, task, prompt):
    rec = drv.base_rec("READ", task, seed, None, task.uniqueness_method, None)
    rec["model"] = "deepseek/deepseek-v4.1-flash-1214-free (via tokenrouter)"
    rec["family"] = fam
    rec["prompt"] = prompt
    print(f"READ seed={seed} {size}x{size} {fam}", flush=True)
    attempts = drv.call_mercury(prompt)
    rec["attempts"] = attempts
    rec["retries"] = len(attempts) - 1
    resp = attempts[-1]
    rec["raw_response"] = resp
    text = resp.get("text", "") if isinstance(resp, dict) else ""
    rec["reply_verbatim"] = text
    rec["usage"] = resp.get("usage")
    rec["finish_reason"] = resp.get("finish_reason")
    if resp.get("error") or not text:
        rec.update(error=resp.get("error", "empty reply"), engine_score=None,
                   my_score=None, score_agreement=None)
        print(f"  -> ERROR {rec['error'][:80]}", flush=True)
    else:
        res = verify.verify_read(task, text)
        rec["engine_result"] = res.to_dict() if hasattr(res, "to_dict") else str(res)
        rec["engine_score"] = res.result
        my_score, ev = drv.independent_read(task, text)
        rec["my_score"] = my_score
        rec["my_evaluation"] = ev
        rec["score_agreement"] = bool(my_score == res.result)
        print(f"  -> engine={res.result} mine={my_score} agree={rec['score_agreement']}", flush=True)
    append_sealed_row(OUT, rec)  # at-write auto-seal
    return rec


failed = []
for item in tasks:
    rec = run_one(*item)
    if rec.get("error"):
        failed.append(item)
    time.sleep(10)

if failed:
    print(f"RETRY ROUND for {len(failed)} errored seeds", flush=True)
    for item in failed:
        run_one(*item)
        time.sleep(10)

print("DONE", OUT, flush=True)
