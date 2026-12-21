#!/usr/bin/env python3
"""Sol all-branch measurement, 2026-12-20 night.

Grid fixed before live calls: 12 stratified rounds x 9 branches = 108 tasks.
Branches: noise-channel, mixed-language, glyph-drawing,
noise-distort-letter, crosslingual-invariance, relational-rules
(levels escalate 8..80: attack/escalation embedded), nested-attack
(depth escalates), mosaic (levels escalate), READ description economy.
Fresh seeds 8812xxxx/8813xxxx (not the Muse extension seeds).
Order is round-interleaved across branches so a quota stop leaves a
representative partial sample. Append-only raw+scored rows, resume by
valid id, provider errors null, any provider failure (rate limit,
quota, or 5xx outage such as HTTP 503) stops the run with no retry --
remaining tasks stay unrun no-data, never model zeros -- and one
transient retry maximum for non-provider errors. Model: gpt-6.1-sol via OpenMinds relay,
effort xhigh, max_tokens 65536, no tools/internet in prompt.
"""
import hashlib, json, os, re, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
from integrity_seal import append_sealed_row

RUST = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.dirname(RUST)
sys.path.insert(0, ROOT)
BIN = os.path.join(RUST, "target/release/symbol-engine")
HELPER = os.path.expanduser("~/workspace/custom-connectors/custom.openminds/bin/openminds_chat.py")
MODEL = "gpt-6.1-sol"
BUILD = "mizan-current-retest-20261220"
TASKS = os.path.join(RUST, "runs/sol-all-branches-tasks-20261220.json")
OUT = os.path.join(RUST, "runs/sol-all-branches-20261220.jsonl")
ROUNDS = 12
OFFSET = int(os.environ.get("SOL_ROUND_OFFSET", "0"))
SETTINGS = {"route": "OpenMinds relay", "reasoning_effort": "xhigh",
            "max_output_tokens": 65536, "tools": "none", "internet": "none"}

def cli(args, stdin=None):
    r = subprocess.run([BIN] + args, input=stdin, capture_output=True, text=True, timeout=300)
    if r.returncode != 0:
        raise RuntimeError(f"{args} rc={r.returncode} {r.stderr[:500]}")
    return json.loads(r.stdout)

def ext_gen(name, seed, params):
    args = ["extension", "gen", "--name", name, "--seed", str(seed)]
    for k, v in params.items():
        args += ["--param", f"{k}={v}"]
    return cli(args)

def ext_score(t, answer):
    args = ["extension", "score", "--name", t["extension"], "--seed", str(t["seed"])]
    for k, v in t["params"].items():
        args += ["--param", f"{k}={v}"]
    return cli(args, stdin=json.dumps({"answer": answer}))

LANGS = ["en", "ar", "de"]
REL_LEVELS = [8, 14, 24, 40, 56, 80, 8, 14, 24, 40, 56, 80]
NESTED = [(8, 3), (14, 3), (24, 4), (40, 5), (56, 6), (80, 6)] * 2
MOSAIC_LEVELS = [8, 12, 16, 24, 32, 40] * 2
READ_FAMS = ["irregular", "symmetry", "tiling", "pyramid"]
READ_SIZES = [13, 17, 21, 25, 33]

def branch_specs(i):
    """One task spec per branch for round i (0-based)."""
    base = 88120000 + i * 100
    noise_variants = [
        {"style": "fixed", "density": "1"},
        {"style": "alternating", "density": "2"},
        {"style": "runs", "density": "2"},
        {"style": "mirrored", "density": "3"},
        {"style": "permutation", "density": "4"},
    ]
    nv = dict(noise_variants[i % 5])
    nv["language"] = "en" if nv["style"] == "permutation" else LANGS[i % 3]
    nv["kind"] = "arithmetic" if i % 2 == 0 else "reverse"
    distort_modes = ["insert", "substitute", "chain-insert"]
    dm = distort_modes[i % 3]
    return [
        ("noise-channel", base + 1, nv),
        ("mixed-language", base + 2,
         {"style": ["fixed", "alternating", "growing", "mirrored"][i % 4]}),
        ("glyph-drawing", base + 3, {}),
        ("noise-distort-letter", base + 4,
         {"mode": dm, "languages": "mixed" if dm.startswith("chain") else LANGS[i % 3]}),
        ("crosslingual-invariance", base + 5, {}),
        ("relational-rules", base + 6, {"level": str(REL_LEVELS[i % 12])}),
        ("nested-attack", base + 7,
         {"level": str(NESTED[i % 12][0]), "depth": str(NESTED[i % 12][1])}),
        ("mosaic", base + 8, {"level": str(MOSAIC_LEVELS[i % 12])}),
    ]

def read_spec(i):
    from engine.drawing import generate_propagation_task
    from engine import textgen
    from engine.description import canonical_description
    fam, size = READ_FAMS[i % 4], READ_SIZES[i % 5]
    seed = 88130000 + i * 100
    while True:
        t = generate_propagation_task(seed=seed, width=size, height=size, family=fam)
        if t is not None and t.unique:
            break
        seed += 1
    # canonical_description is the reference description, not a unique
    # ideal: READ equivalence stays any-description-regenerating-drawing.
    # Saved (engine-private file data, never in the prompt) so a third
    # party can check the regenerated drawing is the scored one.
    canon = canonical_description(t.ideal)
    return {"id": f"read-{i+1}", "branch": "read", "extension": None,
            "family": fam, "size": size, "seed": seed, "params": {},
            "read_spec": {"family": fam, "size": size, "seed": seed},
            "canonical_description": canon,
            "canonical_description_sha256":
                hashlib.sha256(canon.encode()).hexdigest(),
            "prompt": textgen.read_prompt(t), "unique": True,
            "certificate_method": "propagation+semantic-read",
            "checker_id": "engine-verify-read", "answer_domain": "description-text",
            "equivalence": "any-description-regenerating-drawing"}

def prep():
    tasks = []
    for i in range(OFFSET, OFFSET + ROUNDS):
        for name, requested_seed, params in branch_specs(i):
            # Seed policy advance-1000-recorded-v1 (same shape as
            # distort_ladder_20261218.py): only known distort
            # refusal classes skip, by a fixed +1000 step, and
            # every skip is recorded in the task file -- the old
            # reseed here was silent. Unknown errors raise.
            seed, skipped = requested_seed, []
            while True:
                try:
                    g = ext_gen(name, seed, params); break
                except RuntimeError as e:
                    msg = str(e)
                    cls = ("ineligible-entry"
                           if "one-letter distortion needs at least two" in msg
                           else "example-leak-refusal"
                           if "worked example would leak" in msg
                           else "certificate-refusal"
                           if "task refused admission to measurement" in msg
                           else None)
                    if name != "noise-distort-letter" or cls is None:
                        raise
                    skipped.append({"seed": seed, "refusal_class": cls,
                                    "reason": msg.strip()[:500]})
                    if len(skipped) >= 100:
                        raise RuntimeError(
                            f"seed policy exhausted 100 attempts from "
                            f"{requested_seed} ({name} {params})")
                    seed += 1000
            seed_selection = {"policy": "advance-1000-recorded-v1",
                              "requested_seed": requested_seed,
                              "skipped": skipped}
            assert g.get("unique") is True, (name, seed, params)
            assert (g.get("extension"), g.get("seed"), g.get("params")) == \
                (name, seed, params), (name, seed, params, g.get("params"))
            # ideal + hashes + explicit spec are engine-private file
            # data for third-party regeneration/rescoring; they are
            # never inserted into the model-visible prompt.
            t = {"id": f"{name}-{i+1}", "branch": name, "extension": name,
                 "seed": seed, "params": params, "prompt": g["prompt"],
                 "extension_spec": {"extension": name, "seed": seed,
                                    "params": params},
                 "seed_selection": seed_selection,
                 "ideal": g["ideal"],
                 "ideal_sha256":
                     hashlib.sha256(g["ideal"].encode()).hexdigest(),
                 "unique": True, "certificate_method": g.get("certificate_method"),
                 "checker_id": g.get("checker_id"),
                 "answer_domain": g.get("answer_domain"),
                 "equivalence": g.get("equivalence"),
                 "level": (g.get("metadata") or {}).get("level")}
            # synthetic scorer path: ideal must pass, damaged must fail
            s = ext_score(t, g["ideal"])
            assert s["verdict"] == 1, (t["id"], s)
            ds = ext_score(t, g["ideal"] + "\nUNKNOWN-EXTRA-INK")
            assert ds["verdict"] == 0, (t["id"], ds)
            tasks.append(t)
        rt = read_spec(i)
        from engine.drawing import generate_propagation_task
        from engine.description import canonical_description
        from engine import verify
        task = generate_propagation_task(seed=rt["seed"], width=rt["size"],
                                         height=rt["size"], family=rt["family"])
        canon = canonical_description(task.ideal)
        assert verify.verify_read(task, canon).to_dict()["correct"], rt["id"]
        assert not verify.verify_read(task, canon + "\nGARBAGE").to_dict()["correct"], rt["id"]
        tasks.append(rt)
    assert len(tasks) == ROUNDS * 9, len(tasks)
    for t in tasks:
        assert not re.search(r"\bTASK [A-Z0-9]{6,}\b", t["prompt"]) and not re.search(r"\bSEED \d+\b", t["prompt"]), t["id"]
        assert "ideal_sha256" not in t["prompt"] and "extension_spec" not in t["prompt"] and "canonical_description" not in t["prompt"] and "seed_selection" not in t["prompt"], t["id"]
        t["prompt_sha256"] = hashlib.sha256(t["prompt"].encode()).hexdigest()
    assert len({t["prompt_sha256"] for t in tasks}) == len(tasks), "duplicate prompts"
    with open(TASKS, "w") as f:
        json.dump(tasks, f, ensure_ascii=False)
    from collections import Counter
    print("prep OK", len(tasks), dict(Counter(t["branch"] for t in tasks)))
    print("all unique, ideal verdict 1, damaged verdict 0, no TASK/SEED leak, prompts distinct")

def score(t, answer):
    if t["branch"] == "read":
        from engine.drawing import generate_propagation_task
        from engine import verify
        task = generate_propagation_task(seed=t["seed"], width=t["size"],
                                         height=t["size"], family=t["family"])
        d = verify.verify_read(task, answer).to_dict()
        return {"verdict": 1.0 if d["correct"] else 0.0,
                "content_score": 1.0 if d["correct"] else 0.0,
                "content_error_rate": 0.0 if d["correct"] else 1.0,
                "form_error_rate": 0.0 if d["correct"] else 1.0,
                "economy": d["economy"], "canonical_length": d["canonical_length"],
                "model_length": d["model_length"], "issues": d["issues"],
                "classification": "exact" if d["correct"] else "wrong"}
    return ext_score(t, answer)

def call_model(prompt):
    r = subprocess.run([sys.executable, HELPER, "--model", MODEL, "--prompt", prompt,
                        "--effort", "xhigh", "--max-tokens", "65536", "--timeout", "900"],
                       capture_output=True, text=True, timeout=960)
    out = (r.stdout or "").strip()
    try:
        d = json.loads(out)
    except Exception:
        raise RuntimeError(f"non-json rc={r.returncode} out={out[:200]} err={r.stderr[:200]}")
    if "error" in d:
        raise RuntimeError(str(d["error"])[:500])
    return d.get("text") or "", d

PROVIDER_FAILURE_MARKERS = (
    "429", "502", "503", "504", "rate limit", "too many requests",
    "quota", "service temporarily unavailable", "service unavailable",
    "bad gateway", "gateway timeout",
)

def is_provider_failure(err):
    """True when the provider/relay itself failed (rate limit, quota,
    or 5xx outage). Incident 2026-12-20 wave 2: every call returned
    HTTP 503 and the driver retried each of 108 tasks twice instead of
    stopping, writing 109 provider-error rows. A provider failure is
    not a model answer and not a transient per-task error: the run
    stops, remaining tasks stay unrun (no-data), and resume happens
    later on the same task/run files."""
    low = str(err).lower()
    return any(marker in low for marker in PROVIDER_FAILURE_MARKERS)

def run(limit=None, max_workers=4):
    tasks = json.load(open(TASKS))
    if limit:
        tasks = tasks[:limit]
    done = set()
    if os.path.exists(OUT):
        for line in open(OUT):
            try:
                r = json.loads(line)
                if r.get("verdict") in (0, 0.0, 1, 1.0) and "content_error_rate" in r:
                    done.add(r["id"])
            except Exception:
                pass
    print(f"{len(done)} done, {len(tasks)-len(done)} to run", flush=True)
    lock = threading.Lock(); stopped = threading.Event()
    def append(row):
        with lock:
            append_sealed_row(OUT, row)  # at-write auto-seal (sidecar)
    def work(t):
        if t["id"] in done or stopped.is_set():
            return
        t0 = time.time(); err = None
        for attempt in (1, 2):
            if stopped.is_set():
                return
            try:
                text, meta = call_model(t["prompt"])
                base = {"id": t["id"], "branch": t["branch"], "family": t["branch"],
                        "extension": t["extension"], "seed": t["seed"],
                        "params": t["params"], "level": t.get("level"),
                        "model": MODEL, "engine_build": BUILD, "attempt": attempt,
                        "elapsed_s": round(time.time() - t0, 1),
                        "reply_verbatim": text, "returned_model": meta.get("model"),
                        "finish_reason": meta.get("finish_reason"),
                        "usage": meta.get("usage"), "settings": SETTINGS,
                        "prompt_sha256": t["prompt_sha256"],
                        "unique": True,
                        "certificate_method": t["certificate_method"],
                        "checker_id": t["checker_id"],
                        "answer_domain": t["answer_domain"],
                        "equivalence": t["equivalence"]}
                append(base)  # raw before scoring
                s = score(t, text.strip())
                append({**base, **s, "eval_mode": "streaming-current"})
                print(t["id"], "verdict", s["verdict"],
                      "cerr", round(s.get("content_error_rate", -1), 4),
                      "ferr", round(s.get("form_error_rate", -1), 4),
                      "empty", not bool(text.strip()), flush=True)
                return
            except Exception as e:
                err = str(e)
                print(t["id"], "attempt", attempt, "ERROR", err[:240], flush=True)
                if is_provider_failure(err):
                    stopped.set(); break
                if attempt == 1:
                    time.sleep(5)
        append({"id": t["id"], "branch": t["branch"], "family": t["branch"],
                "extension": t["extension"], "seed": t["seed"], "params": t["params"],
                "model": MODEL, "engine_build": BUILD, "error": err, "verdict": None,
                "elapsed_s": round(time.time() - t0, 1), "settings": SETTINGS,
                "prompt_sha256": t["prompt_sha256"]})
    with ThreadPoolExecutor(max_workers=max_workers) as ex:
        list(ex.map(work, tasks))
    print("DONE stopped_provider_limit=", stopped.is_set(), flush=True)

if __name__ == "__main__":
    if sys.argv[1] == "prep":
        prep()
    elif sys.argv[1] == "pilot":
        run(limit=1)
    else:
        run()
