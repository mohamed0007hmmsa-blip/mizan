#!/usr/bin/env python3
"""Matched Sol/DeepSeek retest on current Mizan engine, 2026-12-20.

Same 30 task definitions/seeds as final-rust battery, regenerated and
scored by the current Rust binary. Stratified execution, append-only
raw+scored rows, resume by valid id, provider errors null, rate-limit
stops that provider, one transient retry maximum.
"""
import hashlib, json, os, re, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
from integrity_seal import append_sealed_row

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = os.path.join(ROOT, "target/release/symbol-engine")
BATTERY = os.path.join(ROOT, "runs/current-retest-battery-20261220.json")
BUILD = "mizan-current-retest-20261220"

def cli(args, stdin=None):
    r = subprocess.run([BIN] + args, input=stdin, capture_output=True, text=True, timeout=300)
    if r.returncode != 0:
        raise RuntimeError(f"{args} rc={r.returncode} {r.stderr[:500]}")
    return json.loads(r.stdout)

GEN = [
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
    swap = {"R": "B", "B": "R", "G": "Y", "Y": "G"}
    p = re.sub(r"(?<![A-Za-z])([RBGY])(?![A-Za-z])", lambda m: swap[m.group(1)], prompt)
    if p == prompt:
        raise ValueError("permuted prompt identical")
    return p, swap

def unpermute_reply(reply, swap):
    out=[]
    for line in reply.split("\n"):
        chars=list(line)
        for i in range(0,len(chars)-1,2):
            if chars[i] in swap: chars[i]=swap[chars[i]]
        out.append("".join(chars))
    return "\n".join(out)

def provenance(method):
    return {"unique": True, "certificate_method": method,
            "checker_id": "engine-uniqueness-v1", "answer_domain": "grid-rows",
            "equivalence": "exact-ideal"}

def semantic_args(spec):
    """CLI args for a saved semantic_spec (see independent_reproduction)."""
    if spec["kind"]=="arithmetic":
        return ["semantic","--kind","arithmetic","--a",str(spec["a"]),
                "--b",str(spec["b"]),"--op",spec["op"]]
    if spec["kind"]=="glyph":
        return ["semantic","--kind","glyph","--ch",spec["ch"]]
    if spec["kind"]=="word":
        return ["semantic","--kind","word","--word",spec["word"]]
    raise ValueError(f"unknown semantic kind {spec['kind']!r}")


def build_battery():
    tasks=[]
    for tid,fam,size,content,seed in GEN:
        args=["gen","--seed",str(seed),"--family",fam,"--size",f"{size}x{size}"]
        if content: args += ["--content",content]
        d=cli(args); assert d.get("unique"), tid
        hdr=("You are solving a drawing task. No internet, no tools, no search. "
             "Think as long as you need, then answer with ONLY the drawing: "
             f"{size} lines, each with {size} cells separated by commas. "
             "Each cell is colour=symbol (for example red=*), or . for an empty cell. "
             "No explanation, no extra text, just the drawing.\n\n")
        tasks.append({"id":tid,"kind":"gen","family":fam,"size":size,
                      "content":content or "single","seed":seed,
                      "prompt":hdr+d["prompt"],"task":d,
                      **provenance("propagation")})
    # semantic_spec saved in the task file (engine-private, never in
    # the prompt) so semantic tasks regenerate from artifacts alone.
    for tid,spec in [("sem_arith",{"kind":"arithmetic","a":47,"b":58,"op":"+"}),
                     ("sem_glyph_ya",{"kind":"glyph","ch":"ي"}),
                     ("sem_word",{"kind":"word","word":"CODE"})]:
        d=cli(semantic_args(spec)); assert d.get("unique"), tid
        tasks.append({"id":tid,"kind":"plain","family":"semantic","size":d["height"],
                      "prompt":d["prompt"],"ideal_rows":d["ideal_rows"],
                      "answer_text":d["answer_text"],"width":d["width"],"height":d["height"],
                      "semantic_spec":spec,
                      **provenance("propagation(private-constraints)")})
    for tid,seed in [("comp7",7),("comp11",11)]:
        d=cli(["compositional","--seed",str(seed)]); assert d.get("unique"), tid
        tasks.append({"id":tid,"kind":"plain","family":"compositional","size":d["height"],
                      "prompt":d["prompt"],"ideal_rows":d["ideal_rows"],
                      "width":d["width"],"height":d["height"],"seed":seed,
                      **provenance("propagation(private-constraints)")})
    customs=[("cust_mult",{"question":"What is six times seven?","answer":"42","answer_type":"number"}),
             ("cust_word",{"question":"What is the chemical symbol for gold? Draw it as letters.","answer":"AU","answer_type":"word"}),
             ("cust_multi",{"question":"Draw the year and then the month number below it.",
                            "parts":[{"answer":"2026","answer_type":"number"},
                                     {"answer":"12","answer_type":"number","relation":"below"}]})]
    for tid,spec in customs:
        d=cli(["custom"],stdin=json.dumps(spec)); assert d.get("unique"), tid
        tasks.append({"id":tid,"kind":"plain","family":"custom","size":d["height"],
                      "prompt":d["prompt"],"ideal_rows":d["ideal_rows"],
                      "answer_text":d.get("answer_text"),"width":d["width"],"height":d["height"],
                      "spec":spec,**provenance("propagation(private-constraints)")})
    for tid,fam,size,seed in [("perm_sym25m","symmetry",25,7061),("perm_til25m","tiling",25,7062)]:
        d=cli(["gen","--seed",str(seed),"--family",fam,"--size",f"{size}x{size}","--content","multi"])
        assert d.get("unique"), tid
        p,swap=permute_prompt(d["prompt_symbol"])
        tasks.append({"id":tid,"kind":"permuted","family":fam+"_permuted","size":size,
                      "seed":seed,"prompt":p,"task":d,"swap":swap,
                      **provenance("propagation")})
    assert len(tasks)==30
    for t in tasks:
        assert "TASK " not in t["prompt"] and "SEED " not in t["prompt"], t["id"]
        # Synthetic scorer path + ideal and damaged-ideal checks.
        ideal=ideal_reply(t)
        s=score(t,ideal); assert s["verdict"]==1.0 and s["content_error_rate"]==0, (t["id"],s)
        damaged=ideal+"\nUNKNOWN-EXTRA-INK"
        ds=score(t,damaged); assert ds["verdict"]==0.0, (t["id"],ds)
        t["prompt_sha256"]=hashlib.sha256(t["prompt"].encode()).hexdigest()
    with open(BATTERY,"w") as f: json.dump(tasks,f,ensure_ascii=False)
    print("battery OK 30 unique ideal=1 damaged=0 no TASK/SEED leak")
    for t in tasks: print(t["id"],t["family"],t["size"],len(t["prompt"]),t["prompt_sha256"][:12])

def ideal_reply(t):
    if t["kind"]=="gen": return "\n".join(t["task"]["ideal_rows"])
    if t["kind"]=="permuted":
        cmap={"red":"R","blue":"B","green":"G","yellow":"Y"}; rows=[]
        for row in t["task"]["ideal_rows"]:
            cells=[]
            for c in row.split(","):
                if c==".": cells.append("..")
                else:
                    col,sym=c.split("="); cells.append(cmap[col]+sym)
            rows.append("".join(cells))
        return unpermute_reply("\n".join(rows),t["swap"])
    return "\n".join(t["ideal_rows"])

def extract_grid(reply):
    return [l.rstrip() for l in reply.strip().split("\n") if not l.strip().startswith("```")]

def score_plain(t,reply):
    ideal=t["ideal_rows"]; W,H=t["width"],t["height"]; lines=extract_grid(reply)
    form_issues=abs(len(lines)-H) if len(lines)!=H else 0
    match=0; total=W*H
    for y in range(H):
        line=lines[y] if y<len(lines) else ""
        if len(line)!=W: form_issues+=1
        for x in range(W):
            if x<len(line) and line[x]==ideal[y][x]: match+=1
    # Extra non-empty ink beyond the declared rectangle is content error,
    # never silently ignored. Denominator expands to include those cells.
    extra=0
    for y,line in enumerate(lines):
        for x,ch in enumerate(line):
            if (y>=H or x>=W) and ch not in " .":
                extra+=1
    denom=total+extra
    exact=(lines==ideal)
    content_err=1-match/denom
    form_err=min(1.0,form_issues/max(1,H))
    cls="correct-perfect" if exact else ("correct-imperfect" if content_err<=0.10 else ("undecodable" if content_err>=0.9 else "wrong-imperfect"))
    return {"verdict":1.0 if exact else 0.0,"content_score":match/denom,
            "content_error_rate":content_err,"form_error_rate":form_err,
            "exact_ideal":exact,"semantic_class":cls,"extra_ink_cells":extra}

def score(t,reply):
    if t["kind"]=="plain": return score_plain(t,reply)
    ans="\n".join(extract_grid(reply))
    if t["kind"]=="permuted": ans=unpermute_reply(ans,t["swap"])
    d=cli(["score"],stdin=json.dumps({"task":t["task"],"answer":ans}))
    d["semantic_class"]=None
    return d

MODELS={
 "deepseek1214":(os.path.expanduser("~/workspace/custom-connectors/custom.tokenrouter/bin/tokenrouter_chat.py"),
                 "deepseek/deepseek-v4.1-flash-1214-free",["--max-tokens","65536"],2,
                 {"route":"TokenRouter free route","temperature":0,"max_tokens":65536,"thinking":"route-controlled maximum available; no effort field in helper"}),
 "sol":(os.path.expanduser("~/workspace/custom-connectors/custom.openminds/bin/openminds_chat.py"),
        "gpt-6.1-sol",["--effort","xhigh","--max-tokens","65536"],4,
        {"route":"OpenMinds relay","reasoning_effort":"xhigh","max_output_tokens":65536}),
}

def call_model(helper,model,extra,prompt):
    r=subprocess.run([sys.executable,helper,"--model",model,"--prompt",prompt,"--timeout","900"]+extra,
                     capture_output=True,text=True,timeout=960)
    out=(r.stdout or "").strip()
    try: d=json.loads(out)
    except Exception: raise RuntimeError(f"non-json rc={r.returncode} out={out[:200]} err={r.stderr[:200]}")
    if "error" in d: raise RuntimeError(str(d["error"])[:500])
    return d.get("text") or "", d

def stratified_order(tasks):
    groups={}
    for t in tasks: groups.setdefault(t["family"],[]).append(t)
    ordered=[]; i=0
    while len(ordered)<len(tasks):
        for fam in groups:
            if i<len(groups[fam]): ordered.append(groups[fam][i])
        i+=1
    return ordered

def run_model(name,limit=None):
    helper,model,extra,conc,settings=MODELS[name]
    tasks=stratified_order(json.load(open(BATTERY)))
    if limit: tasks=tasks[:limit]
    path=os.path.join(ROOT,f"runs/current-retest-{name}-20261220.jsonl")
    done=set()
    if os.path.exists(path):
        for line in open(path):
            try:
                r=json.loads(line)
                if r.get("verdict") in (0,0.0,1,1.0) and "content_error_rate" in r: done.add(r["id"])
            except Exception: pass
    lock=threading.Lock(); stopped=threading.Event()
    def append(row):
        with lock:
            append_sealed_row(path,row)  # at-write auto-seal (sidecar)
    def work(t):
        if t["id"] in done or stopped.is_set(): return
        t0=time.time(); err=None
        for attempt in (1,2):
            if stopped.is_set(): return
            try:
                text,meta=call_model(helper,model,extra,t["prompt"])
                base={"id":t["id"],"family":t["family"],"size":t["size"],"seed":t.get("seed"),
                      "model":model,"engine_build":BUILD,"attempt":attempt,
                      "elapsed_s":round(time.time()-t0,1),"reply_verbatim":text,
                      "returned_model":meta.get("model"),"finish_reason":meta.get("finish_reason"),
                      "usage":meta.get("usage"),"settings":settings,
                      "prompt_sha256":t["prompt_sha256"],
                      **{k:t[k] for k in ("unique","certificate_method","checker_id","answer_domain","equivalence")}}
                append(base)  # raw before scoring
                s=score(t,text); row={**base,**s,"eval_mode":"streaming-current"}
                append(row)
                print(name,t["id"],"verdict",s["verdict"],"cerr",round(s["content_error_rate"],4),
                      "ferr",round(s["form_error_rate"],4),"empty",not bool(text.strip()),flush=True)
                return
            except Exception as e:
                err=str(e); print(name,t["id"],"attempt",attempt,"ERROR",err[:240],flush=True)
                if "429" in err or "rate limit" in err.lower() or "too many requests" in err.lower():
                    stopped.set(); break
                if attempt==1: time.sleep(5)
        append({"id":t["id"],"family":t["family"],"size":t["size"],"seed":t.get("seed"),
                "model":model,"engine_build":BUILD,"error":err,"verdict":None,
                "elapsed_s":round(time.time()-t0,1),"settings":settings,
                "prompt_sha256":t["prompt_sha256"]})
    with ThreadPoolExecutor(max_workers=conc) as ex: list(ex.map(work,tasks))
    print(name,"DONE stopped_rate_limit=",stopped.is_set(),flush=True)

if __name__=="__main__":
    if sys.argv[1]=="prep": build_battery()
    elif sys.argv[1]=="pilot": run_model(sys.argv[2],limit=1)
    else: run_model(sys.argv[1])
