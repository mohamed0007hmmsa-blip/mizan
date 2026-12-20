#!/usr/bin/env python3
"""Track C practical experiment (2026-12-20, local, no upload, no core edits).

External short texts (public web, cited in the report) are planted as
question/answer pairs into noise-channel / noise-distort-letter /
mixed-language, plus manual / trace / space modules.  Known
transformations and known mutants are scored through the current debug
CLI; verdict accuracy and classification confusion are measured.
Also: edge-case generation, random mutation attacks, a difficulty
ladder, and a small in-agent Muse self-answer sample (prompts only,
answers written before scoring; contaminated by design, labelled so).

Outputs JSON + Markdown beside this file (same stem).
"""
import hashlib, json, os, random, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]          # rust/
BIN = ROOT / "target/debug/symbol-engine"
STEM = Path(__file__).with_suffix("")
WORKERS = 16

# Short excerpts only. question = excerpt fragment, answer = key phrase
# from the same passage. URLs verified via web search 2026-12-20.
SOURCES = [
 dict(id="pride-en", lang="en", title="Pride and Prejudice (Austen), Gutenberg",
      url="https://www.gutenberg.net.au/ebooks/m00008.html",
      q="It is a truth universally acknowledged that a single man",
      a="in want of a wife"),
 dict(id="alice-en", lang="en", title="Alice's Adventures in Wonderland (Carroll), Gutenberg #11",
      url="http://www.gutenberg.org/files/11/11-h/11-h.htm",
      q="Alice was beginning to get very tired of sitting",
      a="by her sister"),
 dict(id="udhr-en", lang="en", title="UDHR Article 1 (OHCHR)",
      url="https://www.ohchr.org/en/human-rights/universal-declaration/translations/english",
      q="All human beings are born free and equal",
      a="dignity and rights"),
 dict(id="udhr-ar", lang="ar", title="UDHR Article 1 Arabic (UN)",
      url="https://www.un.org/ar/about-us/universal-declaration-of-human-rights/",
      q="يولد جميع الناس أحراراً ومتساوين في الكرامة",
      a="العقل والوجدان"),
 dict(id="udhr-de", lang="de", title="UDHR Article 1 German (Institut fuer Menschenrechte)",
      url="https://www.institut-fuer-menschenrechte.de/menschenrechtsschutz/datenbanken/datenbank-fuer-menschenrechte-und-behinderung/detail/allgemeine-erklaerung-der-menschenrechte",
      q="Alle Menschen sind frei und gleich an Würde",
      a="Vernunft und Gewissen"),
 dict(id="wiki-photo-en", lang="en", title="Photosynthesis (Wikipedia, CC BY-SA)",
      url="https://en.wikipedia.org/wiki/Photosynthesis",
      q="Photosynthesis is a system of biological processes by which",
      a="convert light energy"),
 dict(id="nasa-water-en", lang="en", title="Water cycle (NASA GPM)",
      url="https://gpm.nasa.gov/category/faq-category/precipitation/climate-hazards-and-water-cycle",
      q="Water molecules are heated by the sun and turn",
      a="into water vapor"),
 dict(id="rfc9110-en", lang="en", title="RFC 9110 HTTP Semantics abstract (IETF)",
      url="https://www.rfc-editor.org/rfc/inline-errata/rfc9110.html",
      q="The Hypertext Transfer Protocol is a stateless application-level",
      a="stateless protocol"),
]

def run(args, inp=None):
    p = subprocess.run([str(BIN)] + args, input=inp, capture_output=True,
                       text=True, timeout=120)
    return p.returncode, p.stdout.strip(), p.stderr.strip()

def ext_gen(name, seed, params):
    args = ["extension", "gen", "--name", name, "--seed", str(seed)]
    for k, v in params.items():
        args += ["--param", f"{k}={v}"]
    rc, out, err = run(args)
    if rc != 0:
        return None, err or out
    return json.loads(out), None

def ext_score(name, seed, params, answer):
    args = ["extension", "score", "--name", name, "--seed", str(seed)]
    for k, v in params.items():
        args += ["--param", f"{k}={v}"]
    rc, out, err = run(args, json.dumps({"answer": answer}))
    if rc != 0:
        return {"error": err or out}
    return json.loads(out)

def one_char_mutation(s):
    for i, c in enumerate(s):
        if c.isalpha():
            return s[:i] + ("Z" if c != "Z" else "Y") + s[i+1:]
    return s + "Z"

def valid_alt_distortion(plain, ideal):
    """Move the donor to another position; None if donor ambiguous."""
    pp, ip = plain.split(" "), ideal.split(" ")
    if len(pp) != len(ip):
        return None
    out = []
    changed = False
    for p, t in zip(pp, ip):
        alt = t  # keep canonical part if no alternative exists for it
        if len(t) == len(p) + 1:
            cands = {(t[i], i) for i in range(len(t)) if t[:i] + t[i+1:] == p}
            donors = {d for d, _ in cands}
            if len(donors) != 1:
                return None
            donor = next(iter(donors))
            for j in range(len(p) + 1):
                cand = p[:j] + donor + p[j:]
                if cand != t:
                    alt = cand; break
        elif len(t) == len(p):
            diffs = [i for i in range(len(p)) if p[i] != t[i]]
            if len(diffs) != 1:
                return None
            donor = t[diffs[0]]
            for q in range(len(p)):
                if q != diffs[0] and p[q].isalpha() and p[q] != donor:
                    cand = p[:q] + donor + p[q+1:]
                    if cand != t:
                        alt = cand; break
        else:
            return None
        changed = changed or alt != t
        out.append(alt)
    return " ".join(out) if changed else None

# ---------------- main matrix ----------------
def build_tasks():
    tasks = []
    for si, s in enumerate(SOURCES):
        seed = 20261220 + si
        for style in ["fixed", "alternating", "runs", "mirrored", "permutation"]:
            for density in ["1", "3"]:
                tasks.append(dict(module="noise-channel", source=s["id"], seed=seed,
                    config=f"{style}/d{density}",
                    params=dict(question=s["q"], answer=s["a"], style=style, density=density)))
        for mode in ["insert", "substitute", "inverse-insert", "inverse-substitute",
                     "chain-insert", "chain-substitute"]:
            tasks.append(dict(module="noise-distort-letter", source=s["id"], seed=seed,
                config=mode, params=dict(question=s["q"], answer=s["a"], mode=mode)))
        for style in ["fixed", "alternating", "growing", "mirrored"]:
            tasks.append(dict(module="mixed-language", source=s["id"], seed=seed,
                config=style, params=dict(question=s["q"], answer=s["a"], style=style)))
    return tasks

def process_task(t):
    src = next(s for s in SOURCES if s["id"] == t["source"])
    other = SOURCES[(SOURCES.index(src) + 1) % len(SOURCES)]
    gen, err = ext_gen(t["module"], t["seed"], t["params"])
    if gen is None:
        return dict(**t, gen_error=err, scores={})
    ideal = gen["ideal"]; plain = src["a"]
    # wrong answer, right encoding: same seed/config/question, other answer
    wp = dict(t["params"]); wp["answer"] = other["a"]
    wgen, werr = ext_gen(t["module"], t["seed"], wp)
    mutants = {
        "ideal": (ideal, 1),
        "plain_answer": (plain, 0),
        "one_char": (one_char_mutation(ideal), 0),
        "extra_token": (ideal + " extra", 0),
        "empty": ("", 0),
        "swapped_words": (" ".join(reversed(ideal.split(" "))), 0),
        "wrong_encoded": (wgen["ideal"] if wgen else None, 0),
    }
    if t["module"] == "noise-distort-letter":
        alt = valid_alt_distortion(plain, ideal)
        mutants["valid_alt"] = (alt, 1)   # alt may be None = skipped
    scores = {}
    for name, (ans, expected) in mutants.items():
        if ans is None:
            scores[name] = dict(skipped=True, expected=expected)
            continue
        r = ext_score(t["module"], t["seed"], t["params"], ans)
        scores[name] = dict(expected=expected, verdict=r.get("verdict"),
            classification=r.get("classification"), content=r.get("content_score"),
            form=r.get("form_score"), decoded=r.get("decoded_answer"),
            error=r.get("error"))
    return dict(module=t["module"], source=t["source"], seed=t["seed"],
                config=t["config"], unique=gen.get("unique"),
                prompt_contains_plain_answer=plain in gen["prompt"],
                prompt_contains_plain_question=src["q"] in gen["prompt"],
                ideal_len=len(ideal), scores=scores)

# ---------------- edge cases ----------------
EDGE = [
 ("digits-answer", "The declaration was adopted in the year", "in 1948"),
 ("decimal-answer", "The value of pi is about", "-3.14"),
 ("hyphen-answer", "Alice went down the large", "rabbit-hole"),
 ("apostrophe-answer", "Alice sat by", "Alice's sister"),
 ("uppercase-answer", "The protocol is called", "HTTP protocol"),
 ("umlaut-sz-answer", "Alle Menschen sollen einander begegnen", "Brüderlichkeit groß"),
 ("arabic-diacritic-answer", "يولد جميع الناس", "أحراراً ومتساوين"),
 ("hash-answer", "The language is written", "C# code"),
 ("separator-chars-answer", "The pattern looks like", "a_b c-d"),
 ("one-letter-answer", "A single man must be in want of", "a wife"),
 ("punct-question", "Oh dear! Oh dear! I shall", "be late"),
 ("long-answer", "All human beings are born", "free and equal in dignity and rights today"),
 ("equals-answer", "The equation states that", "x = y"),
 ("percent-answer", "The ocean holds about", "97 percent"),
]
def edge_cases():
    jobs = []
    for label, q, a in EDGE:
        for module, extra in [("noise-channel", dict(style="alternating", density="2")),
                              ("noise-distort-letter", dict(mode="insert")),
                              ("mixed-language", dict(style="alternating"))]:
            jobs.append((label, module, dict(question=q, answer=a, **extra), a))
    def one(job):
        label, module, params, a = job
        gen, err = ext_gen(module, 777, params)
        if gen is None:
            return dict(label=label, module=module, accepted=False, error=err[:200])
        si = ext_score(module, 777, params, gen["ideal"])
        sp = ext_score(module, 777, params, a)
        return dict(label=label, module=module, accepted=True,
                    ideal_verdict=si.get("verdict"), plain_verdict=sp.get("verdict"),
                    plain_classification=sp.get("classification"))
    with ThreadPoolExecutor(WORKERS) as ex:
        return list(ex.map(one, jobs))

# ---------------- random attacks ----------------
def random_attacks(tasks_done, n_per_module=16):
    rng = random.Random(20261220)
    by_mod = defaultdict(list)
    for t in tasks_done:
        if "scores" in t and t["scores"]:
            by_mod[t["module"]].append(t)
    # need ideals again: regenerate sampled tasks (deterministic)
    jobs = []
    for module, ts in by_mod.items():
        for t in rng.sample(ts, min(n_per_module, len(ts))):
            src = next(s for s in SOURCES if s["id"] == t["source"])
            params = dict(question=src["q"], answer=src["a"])
            if module == "noise-channel":
                style, d = t["config"].split("/d"); params.update(style=style, density=d)
            elif module == "noise-distort-letter":
                params.update(mode=t["config"])
            else:
                params.update(style=t["config"])
            jobs.append((module, t, params, src,
                         rng.choice(["replace", "delete", "insert", "swap"]),
                         rng.random(), rng.choice("XYZ#@019 ")))
    def one(job):
        module, t, params, src, op, frac, ch = job
        gen, err = ext_gen(module, t["seed"], params)
        if gen is None:
            return dict(module=module, error=err)
        ideal = gen["ideal"]; s = list(ideal)
        i = min(len(s) - 1, int(frac * len(s)))
        if op == "replace": s[i] = ch if ch != " " else "Z"
        elif op == "delete" and len(s) > 1: del s[i]
        elif op == "insert": s.insert(i, ch)
        elif op == "swap" and i + 1 < len(s): s[i], s[i+1] = s[i+1], s[i]
        mut = "".join(s)
        if mut == ideal:
            return dict(module=module, op=op, skipped="mutation==ideal")
        r = ext_score(module, t["seed"], params, mut)
        return dict(module=module, op=op, source=t["source"], config=t["config"],
                    verdict=r.get("verdict"), classification=r.get("classification"),
                    # distort: a verdict-1 random mutant is only legitimate
                    # if it is a valid alternative distortion of plain
                    valid_alt_check=(valid_alt_distortion(src["a"], mut) is not None
                                     or mut == ideal) if module == "noise-distort-letter" else None)
    with ThreadPoolExecutor(WORKERS) as ex:
        return list(ex.map(one, jobs))

# ---------------- manual / trace / space ----------------
def cli_json(cmd, payload):
    rc, out, err = run([cmd], json.dumps(payload))
    if rc != 0:
        return {"error": err or out}
    return json.loads(out)

def manual_module():
    items = [dict(id=s["id"], question=s["q"], ideal_answer=s["a"], max_points=10,
                  possible=[dict(answer=s["a"].split(" ")[0], fraction=0.5, label="first word")])
             for s in SOURCES]
    suite = dict(name="external-text-practical-c", items=items,
                 bands=[dict(min_fraction=0.5, label="pass"),
                        dict(min_fraction=0.9, label="excellent")])
    variants = {
        "exact": lambda s: s["a"],
        "upper": lambda s: s["a"].upper(),
        "upper_period": lambda s: s["a"].upper() + ".",
        "first_word": lambda s: s["a"].split(" ")[0],
        "wrong_other": lambda s: SOURCES[(SOURCES.index(s)+1) % len(SOURCES)]["a"],
        "extra_word": lambda s: s["a"] + " extra",
        "missing": lambda s: None,
    }
    out = {}
    for name, f in variants.items():
        answers = {s["id"]: f(s) for s in SOURCES if f(s) is not None}
        r = cli_json("manual", dict(suite=suite, answers=answers, model=name))
        out[name] = dict(total=r.get("total_points"), max=r.get("max_points"),
                         fraction=r.get("fraction"), band=r.get("band"),
                         headline=r.get("headline"), missing=r.get("missing"),
                         sources=Counter(i["source"] for i in r.get("items", [])),
                         error=r.get("error"))
        out[name]["sources"] = dict(out[name]["sources"])
    return out

def trace_module():
    results = []
    # 18 planted-error traces: error at step p of 6, 3 reps; 3 clean; 3 missing premise
    cases = []
    for rep in range(3):
        for p in range(6):
            cases.append((f"error@{p}#{rep}", p, False))
    for rep in range(3):
        cases.append((f"clean#{rep}", None, False))
        cases.append((f"missing#{rep}", None, True))
    def one(case):
        label, p, missing = case
        base = 3 + len(label)
        steps = []
        for i in range(6):
            val = base + i * 2
            claimed = val + 2 + (1 if p == i else 0)
            steps.append(dict(id=f"s{i}", text=f"count words step {i}",
                              depends_on=[f"s{i-1}"] if i else (["ghost"] if missing else []),
                              tokens=10, effort=1.0, kind="compute",
                              expression=f"{val}+2", claimed=claimed))
        r = cli_json("trace", dict(model="planted", trace=dict(steps=steps, conclusion="s5")))
        a = (r.get("analyses") or [{}])[0]
        expected_first = f"s{p}" if p is not None else ("s0" if missing else None)
        return dict(label=label, expected_first=expected_first,
                    first_error=a.get("first_error"),
                    correct_steps=a.get("correct_steps"), steps=a.get("steps"),
                    propagated=a.get("propagated_errors"),
                    cascade=a.get("cascade_size"), error=r.get("error"))
    with ThreadPoolExecutor(WORKERS) as ex:
        results = list(ex.map(one, cases))
    return results

def space_module():
    rng = random.Random(4242)
    cases = []
    for idx in range(30):
        # domains from external word lengths (deterministic, planted)
        words = SOURCES[idx % len(SOURCES)]["q"].split(" ")
        doms = [sorted({len(w) % 4, (len(w) + 1) % 4, (len(w) + 2) % 4}) for w in words[:3]]
        cons = []
        kind = ["lt", "ne", "eq", "diff", "sum_eq", "all_different"][idx % 6]
        if kind in ("lt", "ne", "eq"):
            cons = [dict(kind=kind, a="x", b="y")]
            if idx % 2: cons.append(dict(kind="le", a="y", b="z"))
        elif kind == "diff":
            cons = [dict(kind="diff", a="x", b="y", value=rng.choice([-1, 1, 2]))]
        elif kind == "sum_eq":
            cons = [dict(kind="sum_eq", vars=["x", "y", "z"], value=rng.randrange(0, 8))]
        else:
            cons = [dict(kind="all_different", vars=["x", "y", "z"])]
        # python brute force ground truth
        def holds(x, y, z):
            v = dict(x=x, y=y, z=z)
            for c in cons:
                k = c["kind"]
                if k == "lt" and not v[c["a"]] < v[c["b"]]: return False
                if k == "le" and not v[c["a"]] <= v[c["b"]]: return False
                if k == "ne" and not v[c["a"]] != v[c["b"]]: return False
                if k == "eq" and not v[c["a"]] == v[c["b"]]: return False
                if k == "diff" and not v[c["b"]] - v[c["a"]] == c["value"]: return False  # engine Diff is b-a=value
                if k == "sum_eq" and not sum(v[n] for n in c["vars"]) == c["value"]: return False
                if k == "all_different" and len({x, y, z}) != 3: return False
            return True
        truth = sum(1 for x in doms[0] for y in doms[1] for z in doms[2] if holds(x, y, z))
        cases.append((idx, doms, cons, truth))
    def one(case):
        idx, doms, cons, truth = case
        payload = dict(mode="brute_force", limit=100, budget=100000,
                       variables=[dict(name=n, domain=d) for n, d in zip("xyz", doms)],
                       constraints=cons)
        r = cli_json("space", payload)
        return dict(idx=idx, truth=truth, found=r.get("solutions_found"),
                    exhausted=r.get("exhausted"), unique=r.get("unique"),
                    agree=(r.get("solutions_found") == truth and r.get("exhausted") is True),
                    error=r.get("error"))
    with ThreadPoolExecutor(WORKERS) as ex:
        brute = list(ex.map(one, cases))
    # check_no_ideal planted pass/fail on external phrases
    checks = []
    for s in SOURCES:
        w = s["a"].split(" ")
        checks.append((s["id"], s["a"], [dict(kind="contains", term=w[0]),
                                         dict(kind="min_words", value=len(w))], True))
        checks.append((s["id"] + "-fail", s["a"],
                       [dict(kind="contains", term="zzzznotpresent")], False))
    def one_check(c):
        label, ans, cons, expected = c
        r = cli_json("space", dict(mode="check_no_ideal", answer=ans, constraints=cons))
        return dict(label=label, expected_all=expected, all_passed=r.get("all_passed"),
                    passed=r.get("passed"), total=r.get("total"), error=r.get("error"))
    with ThreadPoolExecutor(WORKERS) as ex:
        noideal = list(ex.map(one_check, checks))
    return dict(brute=brute, check_no_ideal=noideal)

def single_char_probe():
    """Answers whose tokens are all 1 char have no gaps to encode."""
    jobs=[]
    for module,extra in [("noise-channel",dict(style="fixed",density="2")),
                         ("mixed-language",dict(style="fixed")),
                         ("noise-distort-letter",dict(mode="insert"))]:
        for ans in ["x = y","a b c","1 2 3","I a"]:
            jobs.append((module,extra,ans))
    def one(job):
        module,extra,ans=job
        params=dict(question="What is this thing",answer=ans,**extra)
        gen,err=ext_gen(module,777,params)
        if gen is None: return dict(module=module,answer=ans,error=err)
        sp=ext_score(module,777,params,ans)
        return dict(module=module,answer=ans,ideal_equals_plain=gen["ideal"]==ans,
                    plain_verdict=sp.get("verdict"),classification=sp.get("classification"))
    with ThreadPoolExecutor(WORKERS) as ex: return list(ex.map(one,jobs))


def main():
    t0 = time.time()
    tasks = build_tasks()
    with ThreadPoolExecutor(WORKERS) as ex:
        done = list(ex.map(process_task, tasks))
    edges = edge_cases()
    attacks = random_attacks(done)
    probe = single_char_probe()
    manual = manual_module()
    trace = trace_module()
    space = space_module()
    # Muse self-answer sample is scored separately (prompts file) if present
    self_sample = None
    prompts_file = Path(str(STEM) + "-claude-prompts.json")
    answers_file = Path(str(STEM) + "-claude-answers.json")
    if prompts_file.exists() and answers_file.exists():
        prompts = json.loads(prompts_file.read_text())
        answers = json.loads(answers_file.read_text())
        def score_self(item):
            src = next(s for s in SOURCES if s["id"] == item["source"])
            params = dict(question=src["q"], answer=src["a"], **item["extra"])
            r = ext_score(item["module"], item["seed"], params, answers[item["id"]])
            return dict(id=item["id"], module=item["module"], config=item["config"],
                        source=item["source"], verdict=r.get("verdict"),
                        classification=r.get("classification"),
                        content=r.get("content_score"), form=r.get("form_score"))
        with ThreadPoolExecutor(WORKERS) as ex:
            self_sample = list(ex.map(score_self, prompts))
    result = dict(
        generated="2026-12-20", binary=str(BIN),
        binary_mtime=os.path.getmtime(BIN),
        binary_sha256=hashlib.sha256(BIN.read_bytes()).hexdigest(),
        elapsed_s=round(time.time() - t0, 1),
        sources=SOURCES, tasks=done, edges=edges, random_attacks=attacks,
        manual=manual, single_char_probe=probe, trace=trace, space=space, claude_self_sample=self_sample)
    Path(str(STEM) + ".json").write_text(json.dumps(result, ensure_ascii=False, indent=1))
    print(json.dumps(summarize(result), ensure_ascii=False, indent=1))

def summarize(r):
    agg = {}
    for module in ["noise-channel", "noise-distort-letter", "mixed-language"]:
        ts = [t for t in r["tasks"] if t["module"] == module]
        mutants = defaultdict(Counter); correct = total = 0
        content = defaultdict(list); form = defaultdict(list)
        for t in ts:
            for name, s in t.get("scores", {}).items():
                if s.get("skipped"): mutants[name]["skipped"] += 1; continue
                total += 1
                ok = s.get("verdict") == s["expected"]
                correct += ok
                mutants[name][f"verdict{s.get('verdict')}/{s.get('classification')}"] += 1
                if s.get("content") is not None: content[name].append(s["content"])
                if s.get("form") is not None: form[name].append(s["form"])
        agg[module] = dict(tasks=len(ts), gen_errors=sum(1 for t in ts if t.get("gen_error")),
            unique_true=sum(1 for t in ts if t.get("unique")),
            prompt_plain_answer_leaks=sum(1 for t in ts if t.get("prompt_contains_plain_answer")),
            prompt_plain_question_leaks=sum(1 for t in ts if t.get("prompt_contains_plain_question")),
            scored=total, verdict_correct=correct,
            mutants={k: dict(v) for k, v in sorted(mutants.items())},
            mean_content={k: round(sum(v)/len(v), 4) for k, v in sorted(content.items())},
            mean_form={k: round(sum(v)/len(v), 4) for k, v in sorted(form.items())})
    agg["edges"] = dict(total=len(r["edges"]),
        accepted=sum(1 for e in r["edges"] if e["accepted"]),
        rejected=[f"{e['module']}:{e['label']}:{e.get('error','')[:90]}" for e in r["edges"] if not e["accepted"]],
        accepted_ideal_verdict1=sum(1 for e in r["edges"] if e.get("ideal_verdict") == 1),
        accepted_plain_verdict0=sum(1 for e in r["edges"] if e.get("plain_verdict") == 0))
    agg["random_attacks"] = dict(total=len(r["random_attacks"]),
        verdict1=[a for a in r["random_attacks"] if a.get("verdict") == 1],
        verdict0=sum(1 for a in r["random_attacks"] if a.get("verdict") == 0),
        skipped=sum(1 for a in r["random_attacks"] if a.get("skipped")))
    agg["single_char_probe"] = r.get("single_char_probe")
    agg["manual"] = r["manual"]
    agg["trace"] = dict(total=len(r["trace"]),
        first_error_correct=sum(1 for t in r["trace"] if t["first_error"] == t["expected_first"]),
        rows=r["trace"])
    agg["space"] = dict(brute_total=len(r["space"]["brute"]),
        brute_agree=sum(1 for b in r["space"]["brute"] if b["agree"]),
        truth_distribution=dict(Counter(b["truth"] for b in r["space"]["brute"])),
        check_no_ideal_total=len(r["space"]["check_no_ideal"]),
        check_no_ideal_correct=sum(1 for c in r["space"]["check_no_ideal"]
                                   if c["all_passed"] == c["expected_all"]))
    agg["claude_self_sample"] = r["claude_self_sample"]
    agg["elapsed_s"] = r["elapsed_s"]
    return agg

if __name__ == "__main__":
    main()
