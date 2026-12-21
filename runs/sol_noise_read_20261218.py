#!/usr/bin/env python3
"""Sol measurement: same noise ladder 40 + READ taught-format 15.
Streaming score, resumable, parallel throttled (3 workers).
"""
import json, os, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
from integrity_seal import append_sealed_row

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
BIN = os.path.join(ROOT, "rust/target/debug/symbol-engine")
HELPER = os.path.expanduser("~/workspace/custom-connectors/custom.openminds/bin/openminds_chat.py")
MODEL = "gpt-6.1-sol"
NOISE_TASKS = os.path.join(ROOT, "runs/noise-ladder-tasks-20261218.json")
NOISE_OUT = os.path.join(ROOT, "runs/noise-ladder-sol-20261218.jsonl")
READ_OUT = os.path.join(ROOT, "runs/read-sol-20261218.jsonl")

lock = threading.Lock()
def append_row(path, row):
    with lock:
        append_sealed_row(path, row)  # at-write auto-seal (sidecar)

def done_ids(path):
    ids = set()
    if os.path.exists(path):
        for line in open(path):
            try: r = json.loads(line)
            except json.JSONDecodeError: continue
            if r.get("verdict") is not None: ids.add(r["id"])
    return ids

def call_sol(prompt):
    for attempt in (1, 2):
        try:
            out = subprocess.run([sys.executable, HELPER, "--model", MODEL,
                                  "--prompt", prompt, "--effort", "xhigh",
                                  "--timeout", "600"],
                                 capture_output=True, text=True, timeout=700)
        except subprocess.TimeoutExpired:
            return {"error": "helper timeout 700s"}, attempt
        try:
            r = json.loads(out.stdout.strip().splitlines()[-1])
        except Exception:
            r = {"error": f"helper unparseable rc={out.returncode}: {out.stdout[:200]} {out.stderr[:200]}"}
        if "error" not in r:
            return r, attempt
        if "429" in str(r["error"]) or "rate" in str(r["error"]).lower() or "limit" in str(r["error"]).lower():
            return r, attempt
    return r, 2

def score_noise(task, answer):
    cmd = [BIN, "extension", "score", "--name", task["extension"], "--seed", str(task["seed"])]
    for k, v in task["params"].items():
        cmd += ["--param", f"{k}={v}"]
    out = subprocess.run(cmd, input=json.dumps({"answer": answer}), capture_output=True, text=True)
    if out.returncode != 0:
        raise RuntimeError(f"score {task['id']}: {out.stderr}")
    return json.loads(out.stdout)

def run_noise():
    tasks = json.load(open(NOISE_TASKS))
    done = done_ids(NOISE_OUT)
    todo = [t for t in tasks if t["id"] not in done]
    print(f"noise: {len(done)} done, {len(todo)} to run", flush=True)
    stop = threading.Event()
    def work(t):
        if stop.is_set(): return
        r, attempts = call_sol(t["prompt"])
        base = {"id": t["id"], "level": t["level"], "seed": t["seed"],
                "extension": t["extension"], "params": t["params"],
                "track": "noise", "model_requested": MODEL, "attempts": attempts}
        if "error" in r:
            append_row(NOISE_OUT, {**base, "error": r["error"], "verdict": None})
            if any(k in str(r["error"]).lower() for k in ("429", "rate", "limit")):
                stop.set()
            print(t["id"], "ERROR", str(r["error"])[:120], flush=True); return
        answer = (r.get("text") or "").strip()
        s = score_noise(t, answer)
        append_row(NOISE_OUT, {**base, "model_returned": r.get("model"),
                               "answer": answer, "empty": answer == "",
                               "usage": r.get("usage"), **s})
        print(t["id"], "verdict", s["verdict"], s["classification"],
              "empty" if not answer else "", flush=True)
    with ThreadPoolExecutor(max_workers=3) as ex:
        list(ex.map(work, todo))
    print("noise done; stop:", stop.is_set(), flush=True)

def read_tasks():
    from engine.drawing import generate_propagation_task
    from engine import textgen
    specs = []
    fams = ["irregular", "symmetry", "tiling", "pyramid"]
    sizes = [13, 17, 21, 25]
    seed = 93100
    for i in range(15):
        fam, size = fams[i % 4], sizes[i % 4]
        while True:
            t = generate_propagation_task(seed=seed, width=size, height=size, family=fam)
            seed += 1
            if t is not None and t.unique:
                break
        specs.append((f"READ-{seed-1}", fam, size, t, textgen.read_prompt(t)))
    return specs

def run_read():
    from engine import verify
    specs = read_tasks()
    done = done_ids(READ_OUT)
    todo = [s for s in specs if s[0] not in done]
    print(f"read: {len(done)} done, {len(todo)} to run", flush=True)
    stop = threading.Event()
    def work(spec):
        if stop.is_set(): return
        tid, fam, size, task, prompt = spec
        r, attempts = call_sol(prompt)
        base = {"id": tid, "family": fam, "size": size, "track": "read",
                "model_requested": MODEL, "attempts": attempts}
        if "error" in r:
            append_row(READ_OUT, {**base, "error": r["error"], "verdict": None})
            if any(k in str(r["error"]).lower() for k in ("429", "rate", "limit")):
                stop.set()
            print(tid, "ERROR", str(r["error"])[:120], flush=True); return
        answer = (r.get("text") or "").strip()
        res = verify.verify_read(task, answer)
        d = res.to_dict()
        append_row(READ_OUT, {**base, "model_returned": r.get("model"),
                              "answer": answer, "empty": answer == "",
                              "usage": r.get("usage"),
                              "verdict": 1 if d["correct"] else 0, **d})
        print(tid, fam, size, "correct", d["correct"], "economy", round(d["economy"], 3),
              "empty" if not answer else "", flush=True)
    with ThreadPoolExecutor(max_workers=3) as ex:
        list(ex.map(work, todo))
    print("read done; stop:", stop.is_set(), flush=True)

if __name__ == "__main__":
    {"noise": run_noise, "read": run_read}[sys.argv[1]]()
