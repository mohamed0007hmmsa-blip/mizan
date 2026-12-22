#!/usr/bin/env python3
"""Re-score saved Sol replies under declared whitespace equivalence.
Historical file untouched; writes a NEW file with old vs new per row."""
import json, subprocess, sys, os
from collections import Counter, defaultdict
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BIN = os.path.join(ROOT, "rust/target/debug/symbol-engine")
SRC = os.path.join(ROOT, "rust/runs/sol-all-branches-20261220.jsonl")
OUT = os.path.join(ROOT, "rust/runs/sol-all-branches-rescored-whitespace-20261221.jsonl")
sys.path.insert(0, ROOT)

rows = [json.loads(l) for l in open(SRC)]
scored = [r for r in rows if r.get("content_score") is not None]
assert len(scored) == 216, len(scored)

def ext_score(r, answer):
    args = [BIN, "extension", "score", "--name", r["extension"], "--seed", str(r["seed"])]
    for k, v in (r.get("params") or {}).items():
        args += ["--param", f"{k}={v}"]
    p = subprocess.run(args, input=json.dumps({"answer": answer}),
                       capture_output=True, text=True, timeout=300)
    if p.returncode != 0:
        raise RuntimeError(f"{r['id']}: {p.stderr[:300]}")
    return json.loads(p.stdout)

out_rows, changes = [], Counter()
per_branch = defaultdict(Counter)
for r in scored:
    answer = r["reply_verbatim"]
    if r["branch"] == "read":
        from engine.drawing import generate_propagation_task
        from engine import verify
        # size/family from task file
        tasks = {t["id"]: t for t in json.load(open(os.path.join(
            ROOT, "rust/runs/sol-all-branches-tasks-20261220.json")))}
        if r["id"] in tasks:
            t = tasks[r["id"]]
        else:
            # Wave-1 READ spec reconstructed from the runner's
            # deterministic formula (task file now holds wave 2).
            i = int(r["id"].split("-")[1]) - 1
            fam = ["irregular", "symmetry", "tiling", "pyramid"][i % 4]
            size = [13, 17, 21, 25, 33][i % 5]
            seed = 88130000 + i * 100
            while True:
                cand = generate_propagation_task(seed=seed, width=size,
                                                 height=size, family=fam)
                if cand is not None and cand.unique:
                    break
                seed += 1
            t = {"seed": seed, "size": size, "family": fam}
        task = generate_propagation_task(seed=t["seed"], width=t["size"],
                                         height=t["size"], family=t["family"])
        d = verify.verify_read(task, answer).to_dict()
        new = {"verdict": 1.0 if d["correct"] else 0.0,
               "content_score": 1.0 if d["correct"] else 0.0,
               "form_score": 1.0 if d["correct"] else 0.0,
               "classification": "exact" if d["correct"] else "wrong"}
    else:
        new = ext_score(r, answer)
    changed = (float(new["verdict"]) != float(r["verdict"]))
    out_rows.append({
        "id": r["id"], "branch": r["branch"],
        "old_verdict": r["verdict"], "new_verdict": new["verdict"],
        "old_content_score": r["content_score"],
        "new_content_score": new["content_score"],
        "old_form_error_rate": r["form_error_rate"],
        "new_form_score": new["form_score"],
        "classification": new["classification"],
        "verdict_changed": changed,
        "rescore_rule": "declared-line-whitespace-equivalence-20261221",
    })
    per_branch[r["branch"]]["n"] += 1
    per_branch[r["branch"]]["old_strict"] += int(float(r["verdict"]) == 1.0)
    per_branch[r["branch"]]["new_strict"] += int(float(new["verdict"]) == 1.0)
    if changed:
        changes[r["branch"]] += 1
        print("CHANGED", r["id"], r["branch"], r["verdict"], "->", new["verdict"],
              new["classification"])

with open(OUT, "w") as f:
    for o in out_rows:
        f.write(json.dumps(o, ensure_ascii=False) + "\n")
print("total", len(out_rows), "changed", sum(changes.values()), dict(changes))
for b in sorted(per_branch):
    c = per_branch[b]
    print(b, c["n"], "old_strict", c["old_strict"], "new_strict", c["new_strict"])
print("wrote", OUT)
