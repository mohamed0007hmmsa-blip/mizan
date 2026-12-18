#!/usr/bin/env python3
"""Streaming scorer for the Muse Mizan battery (setup 2026-12-18).

Reads answers JSONL (default runs/muse-answers.jsonl; each row needs
"id" plus the reply under one of: reply_verbatim, reply, answer, text,
content, response) and the full battery (default
runs/muse-battery-20261218.json). Scores each answer one by one,
appending its result row immediately (flush + fsync) to
runs/muse-results-20261218.jsonl, reusing the scoring logic from
final_rust_battery.py. Already-scored ids (verdict not null) in the
results file are skipped, so re-running resumes instead of duplicating.
Prints summary counts only.
"""
import argparse
import importlib.util
import json
import os
import sys

ROOT = os.path.expanduser("~/workspace/symbol-intelligence-2")
RUNS = os.path.join(ROOT, "runs")
REPLY_FIELDS = ("reply_verbatim", "reply", "answer", "text", "content", "response")


def load_scorer():
    spec = importlib.util.spec_from_file_location(
        "final_rust_battery", os.path.join(RUNS, "final_rust_battery.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.score


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--answers", default=os.path.join(RUNS, "muse-answers.jsonl"))
    ap.add_argument("--battery", default=os.path.join(RUNS, "muse-battery-20261218.json"))
    ap.add_argument("--results", default=os.path.join(RUNS, "muse-results-20261218.jsonl"))
    args = ap.parse_args()

    if not os.path.exists(args.answers):
        print(f"answers file not found: {args.answers}", file=sys.stderr)
        return 2
    if not os.path.exists(args.battery):
        print(f"battery file not found: {args.battery}", file=sys.stderr)
        return 2

    score = load_scorer()
    tasks = {t["id"]: t for t in json.load(open(args.battery))}

    done = set()
    if os.path.exists(args.results):
        for line in open(args.results):
            try:
                r = json.loads(line)
                if r.get("verdict") is not None:
                    done.add(r["id"])
            except Exception:
                pass

    counts = {"scored": 0, "verdict_1": 0, "verdict_0": 0,
              "errors": 0, "skipped_already_scored": 0}
    content_errors = []

    with open(args.results, "a") as out:
        for line in open(args.answers):
            line = line.strip()
            if not line:
                continue
            try:
                row_in = json.loads(line)
            except Exception as e:
                row = {"id": None, "verdict": None, "error": f"bad json: {e}",
                       "eval_mode": "streaming"}
                out.write(json.dumps(row, ensure_ascii=False) + "\n")
                out.flush(); os.fsync(out.fileno())
                counts["errors"] += 1
                continue
            tid = row_in.get("id")
            if tid in done:
                counts["skipped_already_scored"] += 1
                continue
            reply = next((row_in[f] for f in REPLY_FIELDS
                          if isinstance(row_in.get(f), str)), None)
            if tid not in tasks or reply is None:
                row = {"id": tid, "verdict": None,
                       "error": "unknown id" if tid not in tasks else "no reply field",
                       "eval_mode": "streaming"}
                out.write(json.dumps(row, ensure_ascii=False) + "\n")
                out.flush(); os.fsync(out.fileno())
                counts["errors"] += 1
                continue
            t = tasks[tid]
            try:
                s = score(t, reply)
                row = {"id": tid, "family": t["family"], "size": t["size"],
                       "eval_mode": "streaming"}
                row.update(s)
            except Exception as e:
                row = {"id": tid, "family": t["family"], "size": t["size"],
                       "verdict": None, "error": str(e)[:300],
                       "eval_mode": "streaming"}
                counts["errors"] += 1
                out.write(json.dumps(row, ensure_ascii=False) + "\n")
                out.flush(); os.fsync(out.fileno())
                continue
            out.write(json.dumps(row, ensure_ascii=False) + "\n")
            out.flush(); os.fsync(out.fileno())  # streaming: persisted before next answer
            done.add(tid)
            counts["scored"] += 1
            if row.get("verdict") == 1.0:
                counts["verdict_1"] += 1
            elif row.get("verdict") == 0.0:
                counts["verdict_0"] += 1
            if isinstance(row.get("content_error_rate"), (int, float)):
                content_errors.append(row["content_error_rate"])
            print(tid, t["family"], t["size"], "verdict", row.get("verdict"), flush=True)

    print("summary", json.dumps(counts))
    if content_errors:
        print("mean_content_error_rate",
              round(sum(content_errors) / len(content_errors), 4),
              "over", len(content_errors), "scored")
    print("battery_tasks", len(tasks))
    return 0


if __name__ == "__main__":
    sys.exit(main())
