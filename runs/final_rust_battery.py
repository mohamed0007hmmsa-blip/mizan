#!/usr/bin/env python3
"""Final Rust engine retest battery (Mohamed order 2026-12-18).

Tasks generated/scored via Rust CLI. Identical battery for all models.
Append-only JSONL per model, resume skips valid rows, raw reply saved
before scoring, retry cap 2, error rows null score.
"""
import json, os, re, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
from integrity_seal import append_sealed_row

ROOT = os.path.expanduser("~/workspace/symbol-intelligence-2")
BIN = os.path.join(ROOT, "rust/target/release/symbol-engine")
BATTERY = os.path.join(ROOT, "runs/final-rust-battery-20261218.json")
BUILD = "final-rust-engine-20261218"

def cli(args, stdin=None):
    r = subprocess.run([BIN] + args, input=stdin, capture_output=True, text=True, timeout=300)
    if r.returncode != 0:
        raise RuntimeError(f"{args} rc={r.returncode} {r.stderr[:300]}")
    return json.loads(r.stdout)

GEN = [
    # id, family, size, content, seed
    ("sym25", "symmetry", 25, None, 7001), ("sym33", "symmetry", 33, None, 7002),
    ("sym41", "symmetry", 41, None, 7003),
    ("til25", "tiling", 25, None, 7011), ("til33", "tiling", 33, None, 7012),
    ("til41", "tiling", 41, None, 7013),
    ("irr25", "irregular", 25, None, 7021), ("irr33", "irregular", 33, None, 7022),
    ("irr41", "irregular", 41, None, 7023), ("irr25b", "irregular", 25, None, 7024),
    ("pyr25", "pyramid", 25, None, 7031), ("pyr33", "pyramid", 33, None, 7032),
    ("pyr41", "pyramid", 41, None, 7033),
    ("sym25m", "symmetry", 25, "multi", 7041), ("til25m", "tiling", 25, "multi", 7042),
    ("pyr25m", "pyramid", 25, "multi", 7043), ("sym33m", "symmetry", 33, "multi", 7044),
    ("symtil25", "symmetry_tiling", 25, None, 7051),
    ("symirr25", "symmetry_irregular", 25, None, 7052),
    ("symtil33", "symmetry_tiling", 33, None, 7053),
]

def permute_prompt(prompt):
    # Swap colour letters R<->B, G<->Y everywhere they occur as
    # standalone colour codes in prompt_symbol (legend, colour lists,
    # rules, counts and fixed blocks). Colour names stay attached to
    # their meaning, so the legend becomes e.g. B=red, R=blue and the
    # rules refer to B where they referred to R. The scorer applies
    # the same involution to the reply before judging. (The previous
    # version swapped only the names in the legend and then swapped
    # them back with the colour-word pass, leaving the prompt
    # byte-identical while the scorer still unpermuted replies.)
    swap = {"R": "B", "B": "R", "G": "Y", "Y": "G"}
    p = re.sub(r"(?<![A-Za-z])([RBGY])(?![A-Za-z])",
               lambda m: swap[m.group(1)], prompt)
    if p == prompt:
        raise ValueError("permuted prompt is identical to prompt_symbol")
    return p, swap

def unpermute_reply(reply, swap):
    out = []
    for line in reply.split("\n"):
        chars = list(line)
        for i in range(0, len(chars) - 1, 2):
            if chars[i] in swap:
                chars[i] = swap[chars[i]]
        out.append("".join(chars))
    return "\n".join(out)

def semantic_args(spec):
    """CLI args for a saved semantic_spec (see independent_reproduction)."""
    if spec["kind"] == "arithmetic":
        return ["semantic", "--kind", "arithmetic", "--a", str(spec["a"]),
                "--b", str(spec["b"]), "--op", spec["op"]]
    if spec["kind"] == "glyph":
        return ["semantic", "--kind", "glyph", "--ch", spec["ch"]]
    if spec["kind"] == "word":
        return ["semantic", "--kind", "word", "--word", spec["word"]]
    raise ValueError(f"unknown semantic kind {spec['kind']!r}")


def build_battery():
    tasks = []
    for tid, fam, size, content, seed in GEN:
        args = ["gen", "--seed", str(seed), "--family", fam, "--size", f"{size}x{size}"]
        if content: args += ["--content", content]
        d = cli(args)
        assert d.get("unique"), (tid, d)
        hdr = ("You are solving a drawing task. No internet, no tools, no search. "
               "Think as long as you need, then answer with ONLY the drawing: "
               f"{size} lines, each with {size} cells separated by commas. "
               "Each cell is colour=symbol (for example red=*), or . for an empty cell. "
               "No explanation, no extra text, just the drawing.\n\n")
        tasks.append({"id": tid, "kind": "gen", "family": fam, "size": size,
                      "content": content or "single", "seed": seed,
                      "prompt": hdr + d["prompt"], "task": d})
    # semantic: save the generation inputs (semantic_spec) in the task
    # file so the task regenerates from saved artifacts alone; the
    # spec is engine-private file data, never part of the prompt.
    for tid, spec in [("sem_arith", {"kind": "arithmetic", "a": 47, "b": 58, "op": "+"}),
                      ("sem_glyph_ya", {"kind": "glyph", "ch": "ي"}),
                      ("sem_word", {"kind": "word", "word": "CODE"})]:
        d = cli(semantic_args(spec))
        assert d.get("unique"), tid
        tasks.append({"id": tid, "kind": "plain", "family": "semantic", "size": d["height"],
                      "prompt": d["prompt"], "ideal_rows": d["ideal_rows"],
                      "answer_text": d["answer_text"], "width": d["width"], "height": d["height"],
                      "semantic_spec": spec})
    # compositional
    for tid, seed in [("comp7", 7), ("comp11", 11)]:
        d = cli(["compositional", "--seed", str(seed)])
        assert d.get("unique"), tid
        tasks.append({"id": tid, "kind": "plain", "family": "compositional", "size": d["height"],
                      "prompt": d["prompt"], "ideal_rows": d["ideal_rows"],
                      "width": d["width"], "height": d["height"], "seed": seed})
    # custom
    customs = [("cust_mult", {"question": "What is six times seven?", "answer": "42", "answer_type": "number"}),
               ("cust_word", {"question": "What is the chemical symbol for gold? Draw it as letters.", "answer": "AU", "answer_type": "word"}),
               ("cust_multi", {"question": "Draw the year and then the month number below it.",
                               "parts": [{"answer": "2026", "answer_type": "number"},
                                         {"answer": "12", "answer_type": "number", "relation": "below"}]})]
    for tid, spec in customs:
        d = cli(["custom"], stdin=json.dumps(spec))
        assert d.get("unique"), (tid, d)
        tasks.append({"id": tid, "kind": "plain", "family": "custom", "size": d["height"],
                      "prompt": d["prompt"], "ideal_rows": d["ideal_rows"],
                      "answer_text": d.get("answer_text"), "width": d["width"], "height": d["height"],
                      "spec": spec})
    # symbol-permuted variants of multi tasks (prompt_symbol, colour letters swapped)
    for tid, fam, size, seed in [("perm_sym25m", "symmetry", 25, 7061), ("perm_til25m", "tiling", 25, 7062)]:
        d = cli(["gen", "--seed", str(seed), "--family", fam, "--size", f"{size}x{size}", "--content", "multi"])
        assert d.get("unique"), tid
        p, swap = permute_prompt(d["prompt_symbol"])
        tasks.append({"id": tid, "kind": "permuted", "family": fam + "_permuted", "size": size,
                      "seed": seed, "prompt": p, "task": d, "swap": swap})
    assert len(tasks) == 30, len(tasks)
    # prep verification: leak + ideal scores
    for t in tasks:
        assert "TASK " not in t["prompt"] and "SEED " not in t["prompt"], t["id"]
        if t.get("answer_text") and t["id"] in ("sem_arith", "cust_mult", "cust_word"):
            assert str(t["answer_text"]) not in t["prompt"], (t["id"], "leak")
        s = score(t, ideal_reply(t))
        assert s["verdict"] == 1.0, (t["id"], s)
    with open(BATTERY, "w") as f:
        json.dump(tasks, f, ensure_ascii=False)
    print(f"battery OK: {len(tasks)} tasks, all unique, ideal verdict 1, no leak")
    for t in tasks:
        print(t["id"], t["family"], t["size"], len(t["prompt"]))

def ideal_reply(t):
    if t["kind"] == "gen":
        return "\n".join(t["task"]["ideal_rows"])
    if t["kind"] == "permuted":
        # symbol-format ideal: convert word rows to colour-letter+symbol, then permute
        cmap = {"red": "R", "blue": "B", "green": "G", "yellow": "Y"}
        rows = []
        for row in t["task"]["ideal_rows"]:
            cells = []
            for c in row.split(","):
                if c == ".": cells.append("..")
                else:
                    col, sym = c.split("="); cells.append(cmap[col] + sym)
            rows.append("".join(cells))
        return unpermute_reply("\n".join(rows), t["swap"])  # swap is involution
    return "\n".join(t["ideal_rows"])

def extract_grid(reply):
    # strip code fences / surrounding prose lines that cannot be grid rows
    lines = [l.rstrip() for l in reply.strip().split("\n")]
    lines = [l for l in lines if not l.strip().startswith("```")]
    return lines

def score_plain(t, reply):
    ideal = t["ideal_rows"]; W, H = t["width"], t["height"]
    lines = extract_grid(reply)
    # form issues
    form_issues = 0
    if len(lines) != H: form_issues += abs(len(lines) - H)
    match = 0; total = W * H
    for y in range(H):
        line = lines[y] if y < len(lines) else ""
        if len(line) != W: form_issues += 1
        for x in range(W):
            ch = line[x] if x < len(line) else None
            if ch == ideal[y][x]: match += 1
    exact = lines == ideal
    content_err = 1 - match / total
    form_err = min(1.0, form_issues / max(1, H))
    if exact: cls = "correct-perfect"
    elif content_err <= 0.10: cls = "correct-imperfect"
    elif content_err >= 0.9: cls = "undecodable"
    else: cls = "wrong-imperfect"
    return {"verdict": 1.0 if exact else 0.0, "content_score": match / total,
            "content_error_rate": content_err, "form_error_rate": form_err,
            "exact_ideal": exact, "semantic_class": cls}

def score(t, reply):
    if t["kind"] == "plain":
        return score_plain(t, reply)
    ans = reply
    if t["kind"] == "permuted":
        ans = unpermute_reply("\n".join(extract_grid(reply)), t["swap"])
    else:
        ans = "\n".join(extract_grid(reply))
    d = cli(["score"], stdin=json.dumps({"task": t["task"], "answer": ans}))
    d["semantic_class"] = None
    return d

MODELS = {
    "deepseek1214": (os.path.expanduser("~/workspace/custom-connectors/custom.tokenrouter/bin/tokenrouter_chat.py"),
                     "deepseek/deepseek-v4.1-flash-1214-free", ["--max-tokens", "65536"], 3),
    "astra": (os.path.expanduser("~/workspace/custom-connectors/custom.openminds/bin/openminds_chat.py"),
              "gpt-6-astra", ["--effort", "xhigh"], 4),
    "sol": (os.path.expanduser("~/workspace/custom-connectors/custom.openminds/bin/openminds_chat.py"),
            "gpt-6.1-sol", ["--effort", "xhigh"], 4),
}

def call_model(helper, model, extra, prompt):
    r = subprocess.run([sys.executable, helper, "--model", model, "--prompt", prompt,
                        "--timeout", "900"] + extra,
                       capture_output=True, text=True, timeout=960)
    out = (r.stdout or "").strip()
    try:
        d = json.loads(out)
    except Exception:
        raise RuntimeError(f"non-json rc={r.returncode} out={out[:200]} err={r.stderr[:200]}")
    if "error" in d:
        raise RuntimeError(str(d["error"])[:300])
    text = d.get("text") or d.get("content") or ""
    if not text:
        raise RuntimeError(f"empty reply keys={list(d)}")
    return text, d

def stratified_order(tasks):
    """Interleave tasks round-robin across families (Mohamed order
    2026-12-18): execution order must mix families/difficulties so any
    partial run (quota, outage) is a fair stratified sample, never the
    easiest slice first. Same tasks/seeds for every model; only the
    execution order is interleaved, deterministically."""
    groups = {}
    for t in tasks:
        groups.setdefault(t["family"], []).append(t)
    ordered, i = [], 0
    while len(ordered) < len(tasks):
        for fam in groups:
            if i < len(groups[fam]):
                ordered.append(groups[fam][i])
        i += 1
    return ordered

def run_model(name):
    helper, model, extra, conc = MODELS[name]
    tasks = stratified_order(json.load(open(BATTERY)))
    path = os.path.join(ROOT, f"runs/final-rust-{name}-20261218.jsonl")
    done = set()
    if os.path.exists(path):
        for line in open(path):
            try:
                r = json.loads(line)
                if not r.get("error"): done.add(r["id"])
            except Exception: pass
    lock = threading.Lock()
    def work(t):
        if t["id"] in done: return
        t0 = time.time(); err = None
        for attempt in (1, 2):
            try:
                text, meta = call_model(helper, model, extra, t["prompt"])
                row = {"id": t["id"], "family": t["family"], "size": t["size"],
                       "model": model, "engine_build": BUILD, "attempt": attempt,
                       "elapsed_s": round(time.time() - t0, 1),
                       "reply_verbatim": text, "meta_keys": list(meta)}
                with lock:
                    append_sealed_row(path, row)  # at-write auto-seal
                s = score(t, text)  # streaming: evaluate immediately per question
                row.update(s); row["eval_mode"] = "streaming"
                with lock:
                    append_sealed_row(path, row)  # at-write auto-seal
                print(name, t["id"], "verdict", s["verdict"], "cerr", round(s["content_error_rate"], 4), flush=True)
                return
            except Exception as e:
                err = str(e)
                print(name, t["id"], "attempt", attempt, "ERROR", err[:160], flush=True)
                if "503" in err or "429" in err: time.sleep(30)
        row = {"id": t["id"], "family": t["family"], "size": t["size"], "model": model,
               "engine_build": BUILD, "error": err, "verdict": None,
               "elapsed_s": round(time.time() - t0, 1)}
        with lock:
            append_sealed_row(path, row)  # at-write auto-seal
    with ThreadPoolExecutor(max_workers=conc) as ex:
        list(ex.map(work, tasks))
    print(name, "DONE")

def batch_rescore(name):
    """Batch evaluation mode: score every collected reply from disk at once,
    append scored rows. Streaming mode (run_model) scores each reply
    immediately as it arrives; no reply waits unscored there."""
    tasks = {t["id"]: t for t in json.load(open(BATTERY))}
    path = os.path.join(ROOT, f"runs/final-rust-{name}-20261218.jsonl")
    latest = {}
    for line in open(path):
        r = json.loads(line)
        if "reply_verbatim" in r: latest[r["id"]] = r
    for tid, r in latest.items():
        s = score(tasks[tid], r["reply_verbatim"])
        r.update(s); r["eval_mode"] = "batch"
        append_sealed_row(path, r)  # at-write auto-seal
        print(name, tid, "batch verdict", s["verdict"], "cerr", round(s["content_error_rate"], 4))
    print(name, "BATCH DONE", len(latest))

if __name__ == "__main__":
    if sys.argv[1] == "prep": build_battery()
    elif sys.argv[1] == "batch": batch_rescore(sys.argv[2])
    else: run_model(sys.argv[1])  # streaming per-task evaluation
