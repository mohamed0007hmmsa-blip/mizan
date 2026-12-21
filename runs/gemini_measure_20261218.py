#!/usr/bin/env python3
"""Gemini measurement on Mizan (Mohamed order 2026-12-18).
Spatial: 30 tasks, same families/sizes as final-rust battery, FRESH seeds,
stratified order. Noise: same 40 tasks/seeds as Muse/DeepSeek/Sol.
Model gemini-flash-latest (resolves gemini-3.8-flash), thinkingLevel high.
Streaming score, append-only resumable JSONL, raw reply saved, retry cap 2,
429 = hard stop flag. Usage: prep | run
"""
import json, os, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import final_rust_battery as frb
import noise_ladder_20261218 as nl
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
from integrity_seal import append_sealed_row

ROOT = frb.ROOT
HELPER = os.path.expanduser("~/workspace/custom-connectors/custom.gemini/bin/gemini_chat.py")
MODEL = "gemini-flash-latest"
BUILD = "final-rust-engine-20261218"
BATTERY = os.path.join(ROOT, "runs/gemini-spatial-battery-20261218.json")
SP_OUT = os.path.join(ROOT, "runs/gemini-spatial-20261218.jsonl")
NO_OUT = os.path.join(ROOT, "runs/noise-ladder-gemini-20261218.jsonl")
SEED_OFF = 81000

def build_battery():
    tasks = []
    for tid, fam, size, content, seed in frb.GEN:
        seed += SEED_OFF
        args = ["gen", "--seed", str(seed), "--family", fam, "--size", f"{size}x{size}"]
        if content: args += ["--content", content]
        d = frb.cli(args)
        assert d.get("unique"), (tid, d)
        hdr = ("You are solving a drawing task. No internet, no tools, no search. "
               "Think as long as you need, then answer with ONLY the drawing: "
               f"{size} lines, each with {size} cells separated by commas. "
               "Each cell is colour=symbol (for example red=*), or . for an empty cell. "
               "No explanation, no extra text, just the drawing.\n\n")
        tasks.append({"id": tid, "kind": "gen", "family": fam, "size": size,
                      "content": content or "single", "seed": seed,
                      "prompt": hdr + d["prompt"], "task": d})
    # semantic_spec saved in the task file (engine-private, never in
    # the prompt) so semantic tasks regenerate from artifacts alone.
    for tid, spec in [("sem_arith", {"kind": "arithmetic", "a": 63, "b": 47, "op": "+"}),
                      ("sem_glyph_ya", {"kind": "glyph", "ch": "ي"}),
                      ("sem_word", {"kind": "word", "word": "MIZAN"})]:
        d = frb.cli(frb.semantic_args(spec)); assert d.get("unique"), tid
        tasks.append({"id": tid, "kind": "plain", "family": "semantic", "size": d["height"],
                      "prompt": d["prompt"], "ideal_rows": d["ideal_rows"],
                      "answer_text": d["answer_text"], "width": d["width"], "height": d["height"],
                      "semantic_spec": spec})
    for tid, seed in [("comp21", 21), ("comp23", 23)]:
        d = frb.cli(["compositional", "--seed", str(seed)]); assert d.get("unique"), tid
        tasks.append({"id": tid, "kind": "plain", "family": "compositional", "size": d["height"],
                      "prompt": d["prompt"], "ideal_rows": d["ideal_rows"],
                      "width": d["width"], "height": d["height"], "seed": seed})
    customs = [("cust_mult", {"question": "What is eight times nine?", "answer": "72", "answer_type": "number"}),
               ("cust_word", {"question": "What is the chemical symbol for silver? Draw it as letters.", "answer": "AG", "answer_type": "word"}),
               ("cust_multi", {"question": "Draw the year and then the month number below it.",
                               "parts": [{"answer": "2026", "answer_type": "number"},
                                         {"answer": "12", "answer_type": "number", "relation": "below"}]})]
    for tid, spec in customs:
        d = frb.cli(["custom"], stdin=json.dumps(spec)); assert d.get("unique"), (tid, d)
        tasks.append({"id": tid, "kind": "plain", "family": "custom", "size": d["height"],
                      "prompt": d["prompt"], "ideal_rows": d["ideal_rows"],
                      "answer_text": d.get("answer_text"), "width": d["width"], "height": d["height"],
                      "spec": spec})
    for tid, fam, size, seed in [("perm_sym25m", "symmetry", 25, 7061 + SEED_OFF),
                                 ("perm_til25m", "tiling", 25, 7062 + SEED_OFF)]:
        d = frb.cli(["gen", "--seed", str(seed), "--family", fam, "--size", f"{size}x{size}", "--content", "multi"])
        assert d.get("unique"), tid
        p, swap = frb.permute_prompt(d["prompt_symbol"])
        tasks.append({"id": tid, "kind": "permuted", "family": fam + "_permuted", "size": size,
                      "seed": seed, "prompt": p, "task": d, "swap": swap})
    assert len(tasks) == 30
    for t in tasks:
        assert "TASK " not in t["prompt"] and "SEED " not in t["prompt"], t["id"]
        s = frb.score(t, frb.ideal_reply(t))
        assert s["verdict"] == 1.0, (t["id"], s)
    with open(BATTERY, "w") as f:
        json.dump(tasks, f, ensure_ascii=False)
    print("spatial battery OK: 30 fresh-seed tasks, all unique, ideal verdict 1, no leak")

lock = threading.Lock()
stop = threading.Event()

def append_row(path, row):
    with lock:
        append_sealed_row(path, row)  # at-write auto-seal (sidecar)

def done_ids(path):
    ids = set()
    if os.path.exists(path):
        for line in open(path):
            try: r = json.loads(line)
            except Exception: continue
            if r.get("verdict") is not None: ids.add(r["id"])
    return ids

def call(prompt):
    for attempt in (1, 2):
        if stop.is_set():
            return {"error": "stopped: provider rate limit"}, attempt
        out = subprocess.run([sys.executable, HELPER, "--model", MODEL, "--prompt", prompt,
                              "--max-tokens", "65536", "--timeout", "600",
                              "--thinking-level", "high"],
                             capture_output=True, text=True, timeout=660)
        try:
            r = json.loads(out.stdout.strip().splitlines()[-1])
        except Exception:
            r = {"error": f"helper unparseable rc={out.returncode}: {out.stdout[:200]} {out.stderr[:200]}"}
        if "error" not in r:
            return r, attempt
        if "429" in str(r["error"]):
            stop.set()
            return r, attempt
    return r, 2

def run_spatial():
    tasks = frb.stratified_order(json.load(open(BATTERY)))
    done = done_ids(SP_OUT)
    def work(t):
        if t["id"] in done: return
        t0 = time.time()
        r, attempt = call(t["prompt"])
        if "error" in r:
            append_row(SP_OUT, {"id": t["id"], "family": t["family"], "size": t["size"],
                                "model": MODEL, "engine_build": BUILD, "error": r["error"][:400],
                                "verdict": None, "attempt": attempt,
                                "elapsed_s": round(time.time() - t0, 1)})
            print("spatial", t["id"], "ERROR", str(r["error"])[:140], flush=True); return
        text = r.get("text") or ""
        row = {"id": t["id"], "family": t["family"], "size": t["size"], "model": r.get("model"),
               "engine_build": BUILD, "attempt": attempt, "elapsed_s": round(time.time() - t0, 1),
               "reply_verbatim": text, "usage": r.get("usage"),
               "finish_reason": r.get("finish_reason"), "empty_reply": not text.strip()}
        s = frb.score(t, text)  # streaming
        row.update(s); row["eval_mode"] = "streaming"
        append_row(SP_OUT, row)
        print("spatial", t["id"], "verdict", s["verdict"], "cerr", round(s["content_error_rate"], 4), flush=True)
    with ThreadPoolExecutor(max_workers=3) as ex:
        list(ex.map(work, tasks))
    print("SPATIAL DONE stop=", stop.is_set())

def run_noise():
    tasks = nl.load_tasks()
    done = done_ids(NO_OUT)
    def work(t):
        if t["id"] in done: return
        t0 = time.time()
        r, attempt = call(t["prompt"])
        if "error" in r:
            append_row(NO_OUT, {"id": t["id"], "level": t["level"], "model": MODEL,
                                "engine_build": BUILD, "error": r["error"][:400], "verdict": None,
                                "attempt": attempt, "elapsed_s": round(time.time() - t0, 1)})
            print("noise", t["id"], "ERROR", str(r["error"])[:140], flush=True); return
        text = r.get("text") or ""
        # noise answers: last non-empty line, strip fences/backticks
        lines = [l.strip().strip("`") for l in text.strip().splitlines() if l.strip()]
        ans = lines[-1] if lines else ""
        s = nl.score(t, ans)
        row = {"id": t["id"], "level": t["level"], "extension": t["extension"], "seed": t["seed"],
               "model": r.get("model"), "engine_build": BUILD, "attempt": attempt,
               "elapsed_s": round(time.time() - t0, 1), "reply_verbatim": text,
               "answer_extracted": ans, "usage": r.get("usage"),
               "finish_reason": r.get("finish_reason"), "empty_reply": not text.strip(),
               "eval_mode": "streaming"}
        row.update(s)
        append_row(NO_OUT, row)
        print("noise", t["id"], "verdict", s.get("verdict"), s.get("classification"), flush=True)
    with ThreadPoolExecutor(max_workers=3) as ex:
        list(ex.map(work, tasks))
    print("NOISE DONE stop=", stop.is_set())

if __name__ == "__main__":
    if sys.argv[1] == "prep": build_battery()
    else:
        run_spatial()
        if not stop.is_set(): run_noise()
