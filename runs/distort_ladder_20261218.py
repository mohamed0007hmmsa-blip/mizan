#!/usr/bin/env python3
"""Noise/multilingual difficulty ladder: Muse vs DeepSeek 1214, same 30 tasks.
Levels: L1 fixed d1 single-lang, L2 alternating d2 single-lang,
L3 mixed-language, L4 permutation d4. Streaming score per reply, resumable.
Usage: prep | deepseek | score-muse
"""
import hashlib, json, os, re, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
from integrity_seal import append_sealed_row, write_sealed_rows

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, "target/release/symbol-engine")
HELPER = os.path.expanduser("~/workspace/custom-connectors/custom.tokenrouter/bin/tokenrouter_chat.py")
MODEL = "deepseek/deepseek-v4.1-flash-1214-free"
TASKS = os.path.join(ROOT, "runs/distort-ladder-tasks-20261218.json")
PROMPTS = os.path.join(ROOT, "runs/distort-ladder-prompts-20261218.jsonl")
DS_OUT = os.path.join(ROOT, "runs/distort-ladder-deepseek1214-20261218.jsonl")
MUSE_ANS = os.path.join(ROOT, "runs/distort-ladder-muse-answers-20261218.jsonl")
MUSE_OUT = os.path.join(ROOT, "runs/distort-ladder-muse-20261218.jsonl")
LANGS = ["en", "ar", "de"]

def gen(name, seed, params):
    cmd = [BIN, "extension", "gen", "--name", name, "--seed", str(seed)]
    for k, v in params.items():
        cmd += ["--param", f"{k}={v}"]
    out = subprocess.run(cmd, capture_output=True, text=True)
    if out.returncode != 0:
        raise RuntimeError(f"gen {name} {seed} {params}: {out.stderr}")
    return json.loads(out.stdout)

SEED_POLICY = "advance-1000-recorded-v1"
SEED_STEP = 1000
SEED_MAX_ATTEMPTS = 100

def refusal_class(message):
    """Known, skippable refusal classes; anything else is None
    (fail closed: an unknown error must never be reseeded past)."""
    if "one-letter distortion needs at least two alphabetic words" in message:
        return "ineligible-entry"
    if "worked example would leak" in message:
        return "example-leak-refusal"
    if "task refused admission to measurement" in message:
        return "certificate-refusal"
    return None

def gen_with_seed_policy(name, requested_seed, params, gen_fn=None):
    """Deterministic seed-selection policy (2026-12-21).

    Some seeds cannot issue: 98/1638 dataset entries are
    multiplication questions with one eligible word, and a
    certificate/example refusal must never be weakened away.
    Filtering the pool instead would change the seed->entry
    mapping for every seed and break regeneration of saved
    batteries, so a refused seed advances by a fixed step
    (+1000, same mode/languages/level) and every skip is
    recorded with its refusal class -- never silently, never
    cherry-picked. Unknown errors raise. Returns
    (generated, final_seed, seed_selection_record)."""
    gen_fn = gen_fn or gen
    seed = requested_seed
    skipped = []
    for _ in range(SEED_MAX_ATTEMPTS):
        try:
            g = gen_fn(name, seed, params)
            break
        except RuntimeError as e:
            cls = refusal_class(str(e))
            if cls is None:
                raise
            skipped.append({"seed": seed, "refusal_class": cls,
                            "reason": str(e).strip()[:500]})
            seed += SEED_STEP
    else:
        raise RuntimeError(
            f"seed policy exhausted {SEED_MAX_ATTEMPTS} attempts "
            f"from requested seed {requested_seed} ({name} {params})")
    record = {"policy": SEED_POLICY, "requested_seed": requested_seed,
              "skipped": skipped}
    return g, seed, record

def score(task, answer):
    cmd = [BIN, "extension", "score", "--name", task["extension"],
           "--seed", str(task["seed"])]
    for k, v in task["params"].items():
        cmd += ["--param", f"{k}={v}"]
    out = subprocess.run(cmd, input=json.dumps({"answer": answer}),
                         capture_output=True, text=True)
    if out.returncode != 0:
        raise RuntimeError(f"score {task['id']}: {out.stderr}")
    return json.loads(out.stdout)

def build_tasks():
    tasks = []
    for i in range(10):
        lang = LANGS[i % 3]
        tasks.append((1, "noise-distort-letter", 93100 + i,
                      {"mode": "insert", "languages": lang}))
        tasks.append((2, "noise-distort-letter", 93200 + i,
                      {"mode": "substitute", "languages": lang}))
        tasks.append((3, "noise-distort-letter", 93300 + i,
                      {"mode": "chain-insert", "languages": "mixed"}))
    out = []
    for level, name, requested_seed, params in tasks:
        g, seed, seed_selection = gen_with_seed_policy(
            name, requested_seed, params)
        assert g["unique"] is True, (name, seed)
        assert (g.get("extension"), g.get("seed"), g.get("params")) == \
            (name, seed, params), (name, seed, params, g.get("params"))
        # ideal + hashes + explicit spec are engine-private file data
        # for third-party regeneration/rescoring; never in the prompt.
        t = {"id": f"L{level}-{seed}", "level": level, "extension": name,
             "seed": seed, "params": params, "prompt": g["prompt"],
             "extension_spec": {"extension": name, "seed": seed,
                                "params": params},
             "seed_selection": seed_selection,
             "ideal": g["ideal"],
             "ideal_sha256":
                 hashlib.sha256(g["ideal"].encode()).hexdigest(),
             "prompt_sha256":
                 hashlib.sha256(g["prompt"].encode()).hexdigest(),
             "unique": True,
             "certificate_method": g.get("certificate_method"),
             "checker_id": g.get("checker_id"),
             "answer_domain": g.get("answer_domain"),
             "equivalence": g.get("equivalence")}
        assert not re.search(r"\bTASK [A-Z0-9]{6,}\b", t["prompt"]) \
            and not re.search(r"\bSEED \d+\b", t["prompt"]), t["id"]
        assert "ideal_sha256" not in t["prompt"] \
            and "extension_spec" not in t["prompt"] \
            and "seed_selection" not in t["prompt"], t["id"]
        s = score(t, g["ideal"])
        assert s["verdict"] == 1, (t["id"], s)
        out.append(t)
    assert len({t["prompt"] for t in out}) == 30, "duplicate prompts"
    assert len({t["seed"] for t in out}) == 30, "duplicate final seeds"
    assert len({t["id"] for t in out}) == 30, "duplicate ids"
    return out

def prep():
    tasks = build_tasks()
    with open(TASKS, "w") as f:
        json.dump(tasks, f, ensure_ascii=False, indent=1)
    write_sealed_rows(PROMPTS, [{"id": t["id"], "level": t["level"],
                                "prompt": t["prompt"]} for t in tasks])
    print("prep ok: 30 tasks, all unique, ideal verdict 1, prompts distinct")

def load_tasks():
    with open(TASKS) as f:
        return json.load(f)

def done_ids(path):
    ids = set()
    if os.path.exists(path):
        for line in open(path):
            try:
                r = json.loads(line)
            except json.JSONDecodeError:
                continue
            if r.get("verdict") is not None:
                ids.add(r["id"])
    return ids

lock = threading.Lock()
def append_row(path, row):
    with lock:
        append_sealed_row(path, row)  # at-write auto-seal (sidecar)

def call_deepseek(task):
    for attempt in (1, 2):
        out = subprocess.run(
            [sys.executable, HELPER, "--model", MODEL, "--prompt", task["prompt"],
             "--max-tokens", "65536", "--timeout", "300"],
            capture_output=True, text=True, timeout=360)
        try:
            r = json.loads(out.stdout.strip().splitlines()[-1])
        except Exception:
            r = {"error": f"helper unparseable rc={out.returncode}: {out.stdout[:200]} {out.stderr[:200]}"}
        if "error" not in r:
            return r, attempt
        err = str(r["error"])
        if "429" in err or "rate" in err.lower():
            return r, attempt  # hard stop handled by caller flag
    return r, 2

def deepseek():
    tasks = load_tasks()
    done = done_ids(DS_OUT)
    todo = [t for t in tasks if t["id"] not in done]
    print(f"deepseek: {len(done)} done, {len(todo)} to run", flush=True)
    stop = threading.Event()
    def work(t):
        if stop.is_set():
            return
        r, attempts = call_deepseek(t)
        if "error" in r:
            append_row(DS_OUT, {"id": t["id"], "level": t["level"], "seed": t["seed"],
                                "extension": t["extension"], "params": t["params"],
                                "model_requested": MODEL, "error": r["error"],
                                "attempts": attempts, "verdict": None})
            if "429" in str(r["error"]) or "rate" in str(r["error"]).lower():
                stop.set()
            print(t["id"], "ERROR", str(r["error"])[:120], flush=True)
            return
        answer = (r.get("text") or "").strip()
        s = score(t, answer)  # streaming: score immediately
        append_row(DS_OUT, {"id": t["id"], "level": t["level"], "seed": t["seed"],
                            "extension": t["extension"], "params": t["params"],
                            "model_requested": MODEL, "model_returned": r.get("model"),
                            "answer": answer, "usage": r.get("usage"),
                            "finish_reason": r.get("finish_reason"),
                            "attempts": attempts, **s})
        print(t["id"], "verdict", s["verdict"], s["classification"], flush=True)
    with ThreadPoolExecutor(max_workers=3) as ex:
        list(ex.map(work, todo))
    print("deepseek done; rate-limit stop:", stop.is_set())

def score_muse():
    tasks = {t["id"]: t for t in load_tasks()}
    answers = {}
    for line in open(MUSE_ANS):
        r = json.loads(line)
        answers[r["id"]] = r["answer"]
    assert set(answers) == set(tasks), (set(tasks) ^ set(answers))
    if os.path.exists(MUSE_OUT):
        os.remove(MUSE_OUT)
    for tid in sorted(tasks, key=lambda x: (tasks[x]["level"], x)):
        t = tasks[tid]
        s = score(t, answers[tid])
        append_row(MUSE_OUT, {"id": tid, "level": t["level"], "seed": t["seed"],
                              "extension": t["extension"], "params": t["params"],
                              "answer": answers[tid], **s})
        print(tid, s["verdict"], s["classification"])

if __name__ == "__main__":
    {"prep": prep, "deepseek": deepseek, "score-muse": score_muse}[sys.argv[1]]()
