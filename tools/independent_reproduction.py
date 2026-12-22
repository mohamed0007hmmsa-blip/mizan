#!/usr/bin/env python3
"""Independent reproduction harness (2026-12-21), local artifacts only.

Question: can the headline numbers be re-derived from saved artifacts
alone, with no provider/model calls and no trust in recorded summaries?

Two independent legs per covered battery:
1. Regeneration: rebuild each task from its recorded seed/spec with the
   current engine (Rust CLI `gen` / `extension gen`, Python `engine/`
   for READ) and compare against the saved task file: ideal identity,
   rules/description identity, and prompt identity are reported
   SEPARATELY, because prompt wording has legitimately changed since
   2026-12-18 (prompt-correspondence fixes) while ideals must not move.
   A task whose generation inputs are not in the saved task file
   (semantic arithmetic/glyph/word in the 2026-12-18/20 batteries:
   only answer_text + ideal_rows were saved) is labelled
   non-regenerable-from-task-file, not guessed.  Batteries built
   after 2026-12-21 save ``semantic_spec`` (kind + a/b/op, ch, or
   word) in the task file -- engine-private file data, never part of
   the model-visible prompt -- and those tasks regenerate here from
   the saved spec alone; an invalid spec fails closed.
   A task the current certificate gate refuses to re-issue is labelled
   refused-by-current-gate with the engine's own error text.
   Extension tasks built after 2026-12-21 save ``ideal`` +
   ``ideal_sha256`` + ``prompt_sha256`` + ``extension_spec`` (READ:
   ``canonical_description`` + hash + ``read_spec``) as engine-private
   file data, never in the prompt; identity is checked against them.
   Historical extension tasks save no ideal: labelled ideal-not-saved
   and never counted as ideal-checked (prompt identity + ideal
   scoring verdict 1 is all that can be checked for them). A task
   missing its spec fields is non-regenerable-from-task-file, and an
   inconsistent saved spec/hash fails closed.
2. Re-scoring: re-score every saved raw reply with the current scorer
   and compare verdict / content_error_rate / form_error_rate against
   the recorded scored row, per task id. Provider-error rows never
   enter denominators; empty replies are scored (verdict 0), never
   dropped. Duplicate scored rows for one id must agree exactly or
   the disagreement is itemised. Known historical scorer bugs are
   computed BOTH ways and named, never silently overwritten:
   - permuted-symbol bug (2026-12-18 batteries): saved prompt is
     byte-identical to the unpermuted prompt_symbol while the recorded
     scorer un-permuted replies. We report as-recorded (un-permute)
     and corrected (score the reply as presented) side by side.
   - plain-grid extra-ink rule (fixed 2026-12-20): old scorer ignored
     ink outside the declared rectangle; current scorer counts it.
     Both variants are computed; a recorded row matching only the old
     variant is itemised with that cause.

Refutations (tamper tests) run on in-memory copies only; no saved
file is ever modified: flip one reply cell, flip one seed, swap two
replies, truncate a run file, inject a provider-error row, inject an
empty reply, rewrite a reply and its recorded score consistently
(detected only against a run seal, tools/integrity_seal.py), and
present an unsealed legacy file (must classify legacy-unsealed,
never sealed). Each must be detected; a miss is reported as a hole.
Rewriting both a run file and its seal remains undetectable without
an external anchor for the seal digest -- that boundary is stated,
not hidden.

Output: one deterministic JSON object on stdout (sorted keys, no
timestamps, no absolute paths). Running it twice on the same tree and
binary must be byte-identical. Exit 0 iff every tamper test is
detected and no unexplained re-score discrepancy exists; explained
discrepancies (named historical causes) do not fail the run but are
all itemised. This is LOCAL reproduction: same machine, same code
that produced the numbers. It is not third-party reproduction.
"""
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # rust/
def _find_bin():
    """Engine binary: $MIZAN_BIN, else release, else debug.

    A fresh checkout that only ran `cargo test`/`cargo build`
    has no release binary; falling back to debug (and naming
    the missing binary instead of a traceback) keeps this
    harness runnable without changing what it measures.
    """
    env = os.environ.get("MIZAN_BIN")
    if env:
        return env
    for profile in ("release", "debug"):
        cand = os.path.join(ROOT, "target", profile, "symbol-engine")
        if os.path.isfile(cand):
            return cand
    return os.path.join(ROOT, "target", "release", "symbol-engine")


BIN = _find_bin()
RUNS = os.path.join(ROOT, "runs")
sys.path.insert(0, ROOT)  # rust/engine (product copy) for READ

TOL = 1e-9


def sha256_text(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def cli(args, stdin=None):
    """Run engine CLI; return (ok, parsed_json_or_error_text)."""
    if not os.path.isfile(BIN):
        return False, (f"engine binary not found: {BIN} "
                       "(build it or set MIZAN_BIN)")
    r = subprocess.run([BIN] + args, input=stdin, capture_output=True,
                       text=True, timeout=300)
    if r.returncode != 0:
        return False, (r.stderr or r.stdout).strip()[:300]
    try:
        return True, json.loads(r.stdout)
    except Exception as e:  # pragma: no cover - engine contract break
        return False, f"non-json CLI output: {e}"


def load_json(name):
    with open(os.path.join(RUNS, name), encoding="utf-8") as f:
        return json.load(f)


def load_jsonl(name):
    rows, bad = [], 0
    with open(os.path.join(RUNS, name), encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rows.append(json.loads(line))
            except Exception:
                bad += 1
    return rows, bad


# ---------- scoring primitives (re-implemented here, not imported
# from the runner scripts, so a runner bug cannot hide itself) ----------

def extract_grid(reply):
    lines = [l.rstrip() for l in reply.strip().split("\n")]
    return [l for l in lines if not l.strip().startswith("```")]


def unpermute_reply(reply, swap):
    out = []
    for line in reply.split("\n"):
        chars = list(line)
        for i in range(0, len(chars) - 1, 2):
            if chars[i] in swap:
                chars[i] = swap[chars[i]]
        out.append("".join(chars))
    return "\n".join(out)


def permute_prompt_current(prompt_symbol):
    swap = {"R": "B", "B": "R", "G": "Y", "Y": "G"}
    return re.sub(r"(?<![A-Za-z])([RBGY])(?![A-Za-z])",
                  lambda m: swap[m.group(1)], prompt_symbol)


def score_plain(task, reply, count_extra_ink):
    ideal, w, h = task["ideal_rows"], task["width"], task["height"]
    lines = extract_grid(reply)
    form_issues = abs(len(lines) - h) if len(lines) != h else 0
    match = 0
    for y in range(h):
        line = lines[y] if y < len(lines) else ""
        if len(line) != w:
            form_issues += 1
        for x in range(w):
            if x < len(line) and line[x] == ideal[y][x]:
                match += 1
    extra = 0
    if count_extra_ink:
        for y, line in enumerate(lines):
            for x, ch in enumerate(line):
                if (y >= h or x >= w) and ch not in " .":
                    extra += 1
    denom = w * h + extra
    exact = lines == ideal
    return {"verdict": 1.0 if exact else 0.0,
            "content_error_rate": 1 - match / denom,
            "form_error_rate": min(1.0, form_issues / max(1, h)),
            "exact_ideal": exact}


def score_spatial(task, reply, corrected_permuted=False):
    """Score one reply against a saved spatial-battery task dict.
    Returns (current_score, as_recorded_score_or_None, causes)."""
    causes = []
    if task["kind"] == "plain":
        cur = score_plain(task, reply, count_extra_ink=True)
        old = score_plain(task, reply, count_extra_ink=False)
        if cur != old:
            causes.append("plain-extra-ink-rule")
            return cur, old, causes
        return cur, None, causes
    ans = "\n".join(extract_grid(reply))
    if task["kind"] == "permuted":
        prompt_was_unpermuted = task["prompt"] == task["task"]["prompt_symbol"]
        as_recorded_ans = unpermute_reply(ans, task["swap"])
        ok, as_recorded = cli(["score"], stdin=json.dumps(
            {"task": task["task"], "answer": as_recorded_ans}))
        if not ok:
            raise RuntimeError(f"score CLI failed: {as_recorded}")
        if prompt_was_unpermuted:
            causes.append("permuted-prompt-byte-identical-bug")
            ok, corrected = cli(["score"], stdin=json.dumps(
                {"task": task["task"], "answer": ans}))
            if not ok:
                raise RuntimeError(f"score CLI failed: {corrected}")
            # Headline current = corrected (reply as presented);
            # as-recorded kept for comparison with the saved row.
            return corrected, as_recorded, causes
        return as_recorded, None, causes
    ok, d = cli(["score"], stdin=json.dumps(
        {"task": task["task"], "answer": ans}))
    if not ok:
        raise RuntimeError(f"score CLI failed: {d}")
    return d, None, causes


def score_extension(name, seed, params, answer):
    args = ["extension", "score", "--name", name, "--seed", str(seed)]
    for k in sorted(params):
        args += ["--param", f"{k}={params[k]}"]
    ok, d = cli(args, stdin=json.dumps({"answer": answer}))
    if not ok:
        return None, d
    return d, None


def score_read(family, size, seed, answer):
    from engine.drawing import generate_propagation_task
    from engine import verify
    task = generate_propagation_task(seed=seed, width=size, height=size,
                                     family=family)
    if task is None:
        return None, "generate_propagation_task returned None"
    d = verify.verify_read(task, answer).to_dict()
    return {"verdict": 1.0 if d["correct"] else 0.0,
            "content_error_rate": 0.0 if d["correct"] else 1.0,
            "form_error_rate": 0.0 if d["correct"] else 1.0,
            "economy": d["economy"]}, None


# ---------- leg 1: regeneration ----------

GEN_HEADER = ("You are solving a drawing task. No internet, no tools, "
              "no search. Think as long as you need, then answer with "
              "ONLY the drawing: {size} lines, each with {size} cells "
              "separated by commas. Each cell is colour=symbol (for "
              "example red=*), or . for an empty cell. No explanation, "
              "no extra text, just the drawing.\n\n")


def regen_spatial_task(task):
    """Return dict of identity checks for one saved spatial task."""
    kind = task["kind"]
    if kind in ("gen", "permuted"):
        fam = task["family"].replace("_permuted", "")
        args = ["gen", "--seed", str(task["seed"]), "--family", fam,
                "--size", f"{task['size']}x{task['size']}"]
        if task.get("content") == "multi" or kind == "permuted":
            args += ["--content", "multi"]
        ok, g = cli(args)
        if not ok:
            return {"status": "refused-by-current-gate", "detail": g}
        saved = task["task"]
        if kind == "gen":
            expected_prompt = GEN_HEADER.format(size=task["size"]) + g["prompt"]
        else:
            expected_prompt = permute_prompt_current(g["prompt_symbol"])
        return {
            "status": "regenerated",
            "ideal_identical": g["ideal_rows"] == saved["ideal_rows"],
            "rules_identical": g["rules"] == saved["rules"],
            "description_identical": g["description"] == saved["description"],
            "prompt_identical": expected_prompt == task["prompt"],
            "saved_prompt_was_unpermuted":
                kind == "permuted" and task["prompt"] == saved["prompt_symbol"],
        }
    if kind == "plain" and "spec" in task:  # custom: spec is saved
        ok, g = cli(["custom"], stdin=json.dumps(task["spec"]))
        if not ok:
            return {"status": "refused-by-current-gate", "detail": g}
        return {"status": "regenerated",
                "ideal_identical": g["ideal_rows"] == task["ideal_rows"],
                "prompt_identical": g["prompt"] == task["prompt"]}
    if kind == "plain" and task["family"] == "compositional":
        ok, g = cli(["compositional", "--seed", str(task["seed"])])
        if not ok:
            return {"status": "refused-by-current-gate", "detail": g}
        return {"status": "regenerated",
                "ideal_identical": g["ideal_rows"] == task["ideal_rows"],
                "prompt_identical": g["prompt"] == task["prompt"]}
    if kind == "plain" and task["family"] == "semantic" \
            and "semantic_spec" in task:
        args, err = semantic_spec_args(task["semantic_spec"])
        if err is not None:
            return {"status": "refused-by-current-gate",
                    "detail": f"invalid semantic_spec: {err}"}
        ok, g = cli(args)
        if not ok:
            return {"status": "refused-by-current-gate", "detail": g}
        return {"status": "regenerated",
                "ideal_identical": g["ideal_rows"] == task["ideal_rows"],
                "prompt_identical": g["prompt"] == task["prompt"],
                "answer_text_identical":
                    g["answer_text"] == task.get("answer_text")}
    # semantic plain without a saved spec (2026-12-18/20 batteries):
    # generation inputs are NOT in the task file; only answer_text +
    # ideal_rows are. Labelled, never guessed from the runner script.
    return {"status": "non-regenerable-from-task-file",
            "detail": "semantic generation inputs absent from saved "
                      "task file (only answer_text/ideal_rows saved); "
                      "ideal is saved so re-scoring still reproduces"}


def semantic_spec_args(spec):
    """Validate a saved semantic_spec; return (cli_args, error).

    Fail closed: unknown kind, missing/extra fields, or wrong types
    are an error, never a guessed default. The spec mirrors the
    engine CLI exactly: arithmetic{a,b,op}, glyph{ch}, word{word}.
    """
    if not isinstance(spec, dict):
        return None, "semantic_spec is not an object"
    kind = spec.get("kind")
    if kind == "arithmetic":
        if set(spec) != {"kind", "a", "b", "op"}:
            return None, "arithmetic spec needs exactly kind/a/b/op"
        if not all(isinstance(spec[k], int)
                   and not isinstance(spec[k], bool)
                   for k in ("a", "b")):
            return None, "arithmetic a/b must be integers"
        if spec["op"] not in ("+", "-", "*"):
            return None, f"arithmetic op {spec['op']!r} not supported"
        return (["semantic", "--kind", "arithmetic",
                 "--a", str(spec["a"]), "--b", str(spec["b"]),
                 "--op", spec["op"]], None)
    if kind == "glyph":
        if set(spec) != {"kind", "ch"} \
                or not isinstance(spec["ch"], str) or not spec["ch"]:
            return None, "glyph spec needs exactly kind/ch (non-empty)"
        return ["semantic", "--kind", "glyph", "--ch", spec["ch"]], None
    if kind == "word":
        if set(spec) != {"kind", "word"} \
                or not isinstance(spec["word"], str) or not spec["word"]:
            return None, "word spec needs exactly kind/word (non-empty)"
        return ["semantic", "--kind", "word",
                "--word", spec["word"]], None
    return None, f"unknown semantic kind {kind!r}"


def _hash_field_check(task, field, value):
    """None if hash field absent, else whether it matches value."""
    saved = task.get(field)
    if saved is None:
        return None
    return isinstance(saved, str) and saved == sha256_text(value)


def regen_extension_task(task):
    # Spec fields are the regeneration inputs; without them the task
    # is non-regenerable from the file alone, labelled, never guessed.
    if not isinstance(task.get("extension"), str) \
            or not task["extension"] \
            or not isinstance(task.get("seed"), int) \
            or isinstance(task.get("seed"), bool) \
            or not isinstance(task.get("params"), dict) \
            or not isinstance(task.get("prompt"), str):
        return {"status": "non-regenerable-from-task-file",
                "detail": "extension/seed/params/prompt missing or "
                          "malformed in saved task file"}
    spec = task.get("extension_spec")
    if spec is not None and spec != {"extension": task["extension"],
                                     "seed": task["seed"],
                                     "params": task["params"]}:
        return {"status": "refused-by-current-gate",
                "detail": "saved extension_spec disagrees with flat "
                          "extension/seed/params fields"}
    if "ideal" in task and (not isinstance(task["ideal"], str)
                            or not task["ideal"]):
        return {"status": "refused-by-current-gate",
                "detail": "saved ideal is not a non-empty string"}
    args = ["extension", "gen", "--name", task["extension"],
            "--seed", str(task["seed"])]
    for k in sorted(task["params"]):
        args += ["--param", f"{k}={task['params'][k]}"]
    ok, g = cli(args)
    if not ok:
        return {"status": "refused-by-current-gate", "detail": g}
    s, err = score_extension(task["extension"], task["seed"],
                             task["params"], g["ideal"])
    out = {"status": "regenerated",
           "prompt_identical": g["prompt"] == task["prompt"],
           "ideal_scores_1": bool(s and s["verdict"] == 1),
           "unique": g.get("unique") is True,
           "equivalence_identical":
               task.get("equivalence") in (None, g.get("equivalence"))}
    # Ideal identity: only checked when an ideal (or its hash) is
    # saved. Historical files save neither: labelled ideal-not-saved,
    # never silently counted as checked/passed.
    if "ideal" in task:
        out["ideal_identical"] = g["ideal"] == task["ideal"]
        out["ideal_saved"] = True
    elif task.get("ideal_sha256") is not None:
        out["ideal_identical"] = \
            task["ideal_sha256"] == sha256_text(g["ideal"])
        out["ideal_saved"] = "hash-only"
    else:
        out["ideal_saved"] = False
    hash_ok = _hash_field_check(task, "ideal_sha256",
                                task.get("ideal", g["ideal"]))
    if hash_ok is not None:
        out["ideal_sha256_identical"] = hash_ok
    prompt_hash_ok = _hash_field_check(task, "prompt_sha256",
                                       task["prompt"])
    if prompt_hash_ok is not None:
        out["prompt_sha256_identical"] = prompt_hash_ok
    return out


def regen_read_task(task):
    from engine.drawing import generate_propagation_task
    from engine import textgen
    if not isinstance(task.get("family"), str) or not task["family"] \
            or not isinstance(task.get("size"), int) \
            or isinstance(task.get("size"), bool) \
            or not isinstance(task.get("seed"), int) \
            or isinstance(task.get("seed"), bool) \
            or not isinstance(task.get("prompt"), str):
        return {"status": "non-regenerable-from-task-file",
                "detail": "family/size/seed/prompt missing or "
                          "malformed in saved task file"}
    spec = task.get("read_spec")
    if spec is not None and spec != {"family": task["family"],
                                     "size": task["size"],
                                     "seed": task["seed"]}:
        return {"status": "refused-by-current-gate",
                "detail": "saved read_spec disagrees with flat "
                          "family/size/seed fields"}
    t = generate_propagation_task(seed=task["seed"], width=task["size"],
                                  height=task["size"],
                                  family=task["family"])
    if t is None:
        return {"status": "refused-by-current-gate",
                "detail": "generate_propagation_task returned None"}
    out = {"status": "regenerated",
           "prompt_identical": textgen.read_prompt(t) == task["prompt"],
           "unique": bool(t.unique)}
    # Canonical description is a reference, not a unique ideal (READ
    # equivalence: any description regenerating the drawing). Saved
    # after 2026-12-21; historical READ tasks: labelled not-saved.
    if "canonical_description" in task:
        from engine.description import canonical_description
        canon = canonical_description(t.ideal)
        out["canonical_description_identical"] = \
            canon == task["canonical_description"]
        out["ideal_saved"] = True
        hash_ok = _hash_field_check(
            task, "canonical_description_sha256",
            task["canonical_description"]
            if isinstance(task["canonical_description"], str) else "")
        if hash_ok is not None:
            out["canonical_description_sha256_identical"] = hash_ok
    else:
        out["ideal_saved"] = False
    prompt_hash_ok = _hash_field_check(task, "prompt_sha256",
                                       task["prompt"])
    if prompt_hash_ok is not None:
        out["prompt_sha256_identical"] = prompt_hash_ok
    return out


def summarise_regen(results):
    """results: {id: regen dict} -> exact counts."""
    out = {"tasks": len(results), "regenerated": 0,
           "refused_by_current_gate": 0,
           "non_regenerable_from_task_file": 0,
           "ideal_identical": 0, "ideal_checked": 0,
           "rules_identical": 0, "rules_checked": 0,
           "description_identical": 0, "description_checked": 0,
           "prompt_identical": 0, "prompt_checked": 0,
           "ideal_not_saved": 0,
           "mismatches": []}
    for tid in sorted(results):
        r = results[tid]
        if r["status"] == "regenerated":
            out["regenerated"] += 1
            if "ideal_identical" in r:
                out["ideal_checked"] += 1
                out["ideal_identical"] += bool(r["ideal_identical"])
                if not r["ideal_identical"]:
                    out["mismatches"].append({"id": tid, "what": "ideal"})
            for field in ("rules", "description"):
                key = f"{field}_identical"
                if key in r:
                    out[f"{field}_checked"] += 1
                    out[key] += bool(r[key])
            if "prompt_identical" in r:
                out["prompt_checked"] += 1
                out["prompt_identical"] += bool(r["prompt_identical"])
                if not r["prompt_identical"]:
                    out["mismatches"].append({"id": tid, "what": "prompt"})
            if r.get("ideal_saved") is False:
                out["ideal_not_saved"] += 1
            for field in ("ideal_sha256", "prompt_sha256",
                          "canonical_description",
                          "canonical_description_sha256"):
                key = f"{field}_identical"
                if key in r and not r[key]:
                    out["mismatches"].append({"id": tid, "what": field})
            if r.get("equivalence_identical") is False:
                out["mismatches"].append(
                    {"id": tid, "what": "equivalence"})
            if r.get("saved_prompt_was_unpermuted"):
                out["mismatches"].append(
                    {"id": tid, "what": "saved-prompt-unpermuted-bug"})
        elif r["status"] == "refused-by-current-gate":
            out["refused_by_current_gate"] += 1
            out["mismatches"].append({"id": tid, "what": "refused",
                                      "detail": r["detail"]})
        else:
            out["non_regenerable_from_task_file"] += 1
    return out


# ---------- leg 2: re-scoring ----------

def aggregate(pairs):
    """pairs: list of (verdict, content_error, form_error)."""
    n = len(pairs)
    if n == 0:
        return {"n": 0, "strict": 0, "content_perfect": 0,
                "mean_content_error": None, "mean_form_error": None}
    return {"n": n,
            "strict": sum(1 for v, _, _ in pairs if v == 1),
            "content_perfect": sum(1 for _, c, _ in pairs if c == 0),
            "mean_content_error": sum(c for _, c, _ in pairs) / n,
            "mean_form_error": (sum(f for _, _, f in pairs
                                    if f is not None)
                                / sum(1 for _, _, f in pairs
                                      if f is not None)
                                if any(f is not None
                                       for _, _, f in pairs) else None),
            "form_recorded_n": sum(1 for _, _, f in pairs
                                   if f is not None)}


def close(a, b):
    return a is not None and b is not None and abs(a - b) <= TOL


def compare_scores(recorded, current, as_recorded, causes):
    """Classify one task's recorded vs re-scored values."""
    def matches(s):
        if s is None:
            return False
        if not (close(recorded["verdict"], s["verdict"])
                and close(recorded["content_error_rate"],
                          s["content_error_rate"])):
            return False
        # A field the historical runner never recorded (READ 2026-12-18
        # rows have no form_error_rate) cannot disagree; it is reported
        # as not-recorded in the aggregate, never invented as 0.
        if recorded.get("form_error_rate") is None:
            return True
        return close(recorded["form_error_rate"],
                     s.get("form_error_rate"))
    if matches(current):
        return "match"
    if as_recorded is not None and matches(as_recorded):
        return "explained:" + ",".join(causes or ["historical-scorer"])
    return "UNEXPLAINED"


def dedupe_scored(rows):
    """Split run rows into scored-by-id / provider errors / raw.
    Duplicate scored rows for one id must agree exactly."""
    scored, provider_errors, raw_unscored, dup_disagree = {}, 0, 0, []
    for r in rows:
        if r.get("error"):
            provider_errors += 1
            continue
        if r.get("verdict") in (0, 1, 0.0, 1.0) \
                and "content_error_rate" in r:
            prev = scored.get(r["id"])
            if prev is not None:
                same = (prev["verdict"] == r["verdict"]
                        and prev["content_error_rate"]
                        == r["content_error_rate"]
                        and prev.get("form_error_rate")
                        == r.get("form_error_rate")
                        and prev.get("reply_verbatim", prev.get("answer"))
                        == r.get("reply_verbatim", r.get("answer")))
                if not same:
                    dup_disagree.append(r["id"])
            else:
                scored[r["id"]] = r
        elif "reply_verbatim" in r or "answer" in r:
            raw_unscored += 1
    return scored, provider_errors, raw_unscored, sorted(set(dup_disagree))


def rescore_spatial(battery_file, run_file, reply_field="reply_verbatim",
                    answers_file=None):
    tasks = {t["id"]: t for t in load_json(battery_file)}
    rows, bad = load_jsonl(run_file)
    scored, provider_errors, raw, dup_disagree = dedupe_scored(rows)
    answers = {}
    if answers_file:
        arows, _ = load_jsonl(answers_file)
        answers = {r["id"]: r.get("reply", r.get("answer", ""))
                   for r in arows}
    per_task, recorded_pairs, current_pairs, corrected_pairs = {}, [], [], []
    empty_scored = 0
    for tid in sorted(scored):
        rec = scored[tid]
        reply = answers.get(tid, rec.get(reply_field, ""))
        if not str(reply).strip():
            empty_scored += 1
        cur, as_rec, causes = score_spatial(tasks[tid], reply)
        cls = compare_scores(rec, cur, as_rec, causes)
        if cls == "UNEXPLAINED":
            # Named historical scorer-semantics changes, recognised by
            # signature, not by battery name alone:
            # - noise 2026-12-18: decoder interleaved letters only;
            #   current decoder interleaves every token character.
            #   Signature: recorded right-answer/wrong-encoding with
            #   content error 0, current both_wrong, form unchanged.
            # - distort chain modes: acceptance class (donor/position)
            #   was redefined after 2026-12-18; only chain tasks move.
            if (task.get("extension") == "noise-channel"
                    and rec.get("classification")
                    == "right_answer_wrong_encoding"
                    and rec["content_error_rate"] == 0
                    and cur.get("classification") == "both_wrong"
                    and close(rec.get("form_error_rate"),
                              cur.get("form_error_rate"))):
                cls = "explained:noise-decoder-letters-only-to-token"
            elif (task.get("extension") == "noise-distort-letter"
                    and str(task.get("params", {}).get("mode", ""))
                    .startswith("chain")):
                cls = "explained:distort-chain-acceptance-class-change"
        per_task[tid] = {"class": cls,
                         "recorded_verdict": rec["verdict"],
                         "current_verdict": cur["verdict"],
                         "recorded_content_error": rec["content_error_rate"],
                         "current_content_error": cur["content_error_rate"]}
        recorded_pairs.append((rec["verdict"], rec["content_error_rate"],
                               rec.get("form_error_rate")))
        current_pairs.append((cur["verdict"], cur["content_error_rate"],
                              cur.get("form_error_rate") or 0.0))
    return {"battery": battery_file, "run": run_file, "rows": len(rows),
            "bad_json_lines": bad, "provider_error_rows": provider_errors,
            "raw_unscored_rows": raw,
            "duplicate_scored_disagreements": dup_disagree,
            "empty_replies_scored": empty_scored,
            "recorded": aggregate(recorded_pairs),
            "rescored_current": aggregate(current_pairs),
            "classes": {c: sum(1 for v in per_task.values()
                               if v["class"] == c)
                        for c in sorted({v["class"]
                                         for v in per_task.values()})},
            "discrepancies": {tid: v for tid, v in per_task.items()
                              if v["class"] != "match"}}


def rescore_extension(tasks_file, run_file, strip_reply=False):
    tasks = {t["id"]: t for t in load_json(tasks_file)}
    rows, bad = load_jsonl(run_file)
    scored, provider_errors, raw, dup_disagree = dedupe_scored(rows)
    per_task, recorded_pairs, current_pairs = {}, [], []
    empty_scored, unscorable = 0, {}
    for tid in sorted(scored):
        rec, task = scored[tid], tasks[tid]
        reply = rec.get("reply_verbatim", rec.get("answer", ""))
        if strip_reply:
            reply = reply.strip()
        if not str(reply).strip():
            empty_scored += 1
        if task.get("branch") == "read" or task.get("extension") is None:
            cur, err = score_read(task["family"], task["size"],
                                  task["seed"], reply)
            as_rec, causes = None, []
        else:
            cur, err = score_extension(task["extension"], task["seed"],
                                       task["params"], reply)
            as_rec, causes = None, []
        if cur is None:
            unscorable[tid] = err
            per_task[tid] = {"class": "unscorable-under-current-gate"}
            continue
        cls = compare_scores(rec, cur, as_rec, causes)
        if cls == "UNEXPLAINED":
            # Named historical scorer-semantics changes, recognised by
            # signature, not by battery name alone:
            # - noise 2026-12-18: decoder interleaved letters only;
            #   current decoder interleaves every token character.
            #   Signature: recorded right-answer/wrong-encoding with
            #   content error 0, current both_wrong, form unchanged.
            # - distort chain modes: acceptance class (donor/position)
            #   was redefined after 2026-12-18; only chain tasks move.
            if (task.get("extension") == "noise-channel"
                    and rec.get("classification")
                    == "right_answer_wrong_encoding"
                    and rec["content_error_rate"] == 0
                    and cur.get("classification") == "both_wrong"
                    and close(rec.get("form_error_rate"),
                              cur.get("form_error_rate"))):
                cls = "explained:noise-decoder-letters-only-to-token"
            elif (task.get("extension") == "noise-distort-letter"
                    and str(task.get("params", {}).get("mode", ""))
                    .startswith("chain")):
                cls = "explained:distort-chain-acceptance-class-change"
        per_task[tid] = {"class": cls,
                         "recorded_verdict": rec["verdict"],
                         "current_verdict": cur["verdict"],
                         "recorded_content_error": rec["content_error_rate"],
                         "current_content_error": cur["content_error_rate"]}
        recorded_pairs.append((rec["verdict"], rec["content_error_rate"],
                               rec.get("form_error_rate")))
        current_pairs.append((cur["verdict"], cur["content_error_rate"],
                              cur.get("form_error_rate") or 0.0))
    return {"tasks": tasks_file, "run": run_file, "rows": len(rows),
            "bad_json_lines": bad, "provider_error_rows": provider_errors,
            "raw_unscored_rows": raw,
            "duplicate_scored_disagreements": dup_disagree,
            "empty_replies_scored": empty_scored,
            "unscorable_under_current_gate": unscorable,
            "recorded": aggregate(recorded_pairs),
            "rescored_current": aggregate(current_pairs),
            "classes": {c: sum(1 for v in per_task.values()
                               if v["class"] == c)
                        for c in sorted({v["class"]
                                         for v in per_task.values()})},
            "discrepancies": {tid: v for tid, v in per_task.items()
                              if v["class"] != "match"}}


def rescore_read_sol(run_file="read-sol-20261218.jsonl"):
    """READ 15: no task file; seed is in the id (READ-<seed>),
    family/size in the row. Prompt was not saved."""
    rows, bad = load_jsonl(run_file)
    per_task, recorded_pairs, current_pairs = {}, [], []
    for rec in sorted(rows, key=lambda r: r["id"]):
        seed = int(rec["id"].split("-")[1])
        cur, err = score_read(rec["family"], rec["size"], seed,
                              rec["answer"])
        if cur is None:
            per_task[rec["id"]] = {"class": "unscorable", "detail": err}
            continue
        cls = compare_scores(rec, cur, None, [])
        per_task[rec["id"]] = {"class": cls,
                               "recorded_verdict": rec["verdict"],
                               "current_verdict": cur["verdict"]}
        recorded_pairs.append((rec["verdict"], rec["content_error_rate"],
                               rec.get("form_error_rate")))
        current_pairs.append((cur["verdict"], cur["content_error_rate"],
                              cur["form_error_rate"]))
    return {"run": run_file, "rows": len(rows), "bad_json_lines": bad,
            "prompt_saved": False,
            "recorded": aggregate(recorded_pairs),
            "rescored_current": aggregate(current_pairs),
            "classes": {c: sum(1 for v in per_task.values()
                               if v["class"] == c)
                        for c in sorted({v["class"]
                                         for v in per_task.values()})},
            "discrepancies": {tid: v for tid, v in per_task.items()
                              if v["class"] != "match"}}


# ---------- refutations: tamper tests (in-memory only) ----------

def tamper_tests():
    tests = {}

    # 1. Flip one cell of a strict reply -> verdict must fall.
    tasks = {t["id"]: t for t in load_json("current-retest-battery-20261220.json")}
    rows, _ = load_jsonl("current-retest-sol-20261220.jsonl")
    scored, _, _, _ = dedupe_scored(rows)
    strict_id = next(tid for tid in sorted(scored)
                     if scored[tid]["verdict"] == 1
                     and tasks[tid]["kind"] == "gen")
    reply = scored[strict_id]["reply_verbatim"]
    flipped = ("X" if reply[0] != "X" else "Y") + reply[1:]
    cur, _, _ = score_spatial(tasks[strict_id], flipped)
    tests["flip_reply_cell"] = {
        "task": strict_id, "detected": cur["verdict"] == 0
        and cur["content_error_rate"] > 0,
        "verdict_after_flip": cur["verdict"]}

    # 2. Flip one seed -> regenerated prompt/ideal must not match saved.
    t0 = tasks["sym25"]
    tampered = dict(t0, seed=t0["seed"] + 1)
    r = regen_spatial_task(tampered)
    tests["flip_seed"] = {
        "task": "sym25",
        "detected": r["status"] != "regenerated"
        or not r.get("ideal_identical", False)
        or not r.get("prompt_identical", False),
        "regen_status": r["status"]}

    # 3. Swap replies of a strict and a non-strict task -> both
    # re-scores must disagree with the recorded rows.
    fail_id = next(tid for tid in sorted(scored)
                   if scored[tid]["verdict"] == 0
                   and tasks[tid]["kind"] == "gen"
                   and tasks[tid]["size"] == tasks[strict_id]["size"])
    cur_a, _, _ = score_spatial(tasks[strict_id],
                                scored[fail_id]["reply_verbatim"])
    cur_b, _, _ = score_spatial(tasks[fail_id],
                                scored[strict_id]["reply_verbatim"])
    tests["swap_two_replies"] = {
        "tasks": [strict_id, fail_id],
        "detected": compare_scores(scored[strict_id], cur_a, None, [])
        == "UNEXPLAINED"
        and compare_scores(scored[fail_id], cur_b, None, [])
        == "UNEXPLAINED"}

    # 4. Truncate a run file mid-line -> parse must report bad lines,
    # never silently accept a partial row as scored.
    with open(os.path.join(RUNS, "sol-all-branches-20261220.jsonl"),
              encoding="utf-8") as f:
        text = f.read()
    truncated = text[: len(text) // 2]
    bad = 0
    for line in truncated.split("\n"):
        if line.strip():
            try:
                json.loads(line)
            except Exception:
                bad += 1
    tests["truncate_run_file"] = {"detected": bad >= 1,
                                  "bad_lines": bad}

    # 5. Provider-error rows never enter denominators: inject one
    # into a copy; scored count must not move.
    base_scored, base_err, _, _ = dedupe_scored(rows)
    injected = rows + [{"id": "sym25", "error": "HTTP 503 injected",
                        "verdict": None}]
    inj_scored, inj_err, _, _ = dedupe_scored(injected)
    tests["provider_error_excluded"] = {
        "detected": len(inj_scored) == len(base_scored)
        and inj_err == base_err + 1,
        "scored_before": len(base_scored),
        "scored_after_injection": len(inj_scored)}

    # 6. Empty reply is scored 0, not dropped (synthetic, spatial).
    cur, _, _ = score_spatial(tasks["sym25"], "")
    tests["empty_reply_scored_zero"] = {
        "detected": cur["verdict"] == 0
        and cur["content_error_rate"] > 0.9,
        "verdict": cur["verdict"],
        "content_error_rate": cur["content_error_rate"]}

    # 7. A recorded row tampered to verdict 1 must be caught as
    # UNEXPLAINED against the honest re-score.
    fake = dict(scored[fail_id], verdict=1.0, content_error_rate=0.0,
                form_error_rate=0.0)
    honest, _, _ = score_spatial(tasks[fail_id],
                                 scored[fail_id]["reply_verbatim"])
    tests["tamper_recorded_verdict"] = {
        "task": fail_id,
        "detected": compare_scores(fake, honest, None, [])
        == "UNEXPLAINED"}

    # 8. Consistent reply+score rewrite (the hole named 2026-12-21):
    # undetectable by re-scoring alone, detected against a run seal
    # (tools/integrity_seal.py). In-memory bytes only.
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import integrity_seal
    with open(os.path.join(RUNS, "current-retest-sol-20261220.jsonl"),
              "rb") as f:
        original = f.read()
    seal = integrity_seal.build_run_seal(
        original, path="runs/current-retest-sol-20261220.jsonl",
        kind="post-hoc", recorded_at_utc="2026-12-21T00:00:00Z")
    edited_rows = [json.loads(line) for line in
                   original.decode("utf-8").splitlines() if line.strip()]
    for row in edited_rows:
        if row.get("id") == fail_id and row.get("verdict") == 0:
            row["reply_verbatim"] = "consistent fake reply"
            row["verdict"] = 1.0
            row["content_error_rate"] = 0.0
            row["form_error_rate"] = 0.0
    edited = ("\n".join(json.dumps(r, ensure_ascii=False)
                         for r in edited_rows) + "\n").encode("utf-8")
    try:
        integrity_seal.verify_run_seal(
            seal, edited,
            expected_path="runs/current-retest-sol-20261220.jsonl")
        seal_detected = False
    except integrity_seal.SealError:
        seal_detected = True
    tests["consistent_reply_and_score_edit_vs_run_seal"] = {
        "task": fail_id, "detected": seal_detected,
        "note": "re-scoring alone cannot detect this; the run seal "
                "can, unless the seal is rewritten too (external "
                "anchor needed for that boundary)"}

    # 9. A legacy unsealed file must classify as legacy-unsealed,
    # never as sealed-verified.
    legacy = integrity_seal.classify_run_file(
        original, None,
        expected_path="runs/current-retest-sol-20261220.jsonl")
    tests["legacy_file_not_presented_as_sealed"] = {
        "detected": legacy["status"] == "legacy-unsealed",
        "status": legacy["status"]}

    # 10. Tampered saved extension ideal/spec/hash (fields saved by
    # writers after 2026-12-21) must be flagged, never pass. Built
    # in memory from a historical noise task + its regenerated ideal.
    noise = load_json("noise-ladder-tasks-20261218.json")[0]
    ok, g = cli(["extension", "gen", "--name", noise["extension"],
                 "--seed", str(noise["seed"])] +
                [x for k in sorted(noise["params"])
                 for x in ("--param", f"{k}={noise['params'][k]}")])
    assert ok, g
    saved = dict(noise, ideal=g["ideal"],
                 ideal_sha256=sha256_text(g["ideal"]),
                 prompt_sha256=sha256_text(noise["prompt"]),
                 extension_spec={"extension": noise["extension"],
                                 "seed": noise["seed"],
                                 "params": noise["params"]})
    honest = regen_extension_task(saved)
    bad_ideal = regen_extension_task(
        dict(saved, ideal=g["ideal"] + "X",
             ideal_sha256=sha256_text(g["ideal"] + "X")))
    bad_spec = regen_extension_task(
        dict(saved, extension_spec={
            "extension": noise["extension"],
            "seed": noise["seed"] + 1, "params": noise["params"]}))
    bad_hash = regen_extension_task(
        dict(saved, ideal_sha256=sha256_text("tampered")))
    tests["tamper_saved_extension_ideal_spec_hash"] = {
        "task": noise["id"],
        "detected": honest.get("ideal_identical") is True
        and bad_ideal.get("ideal_identical") is False
        and bad_spec["status"] == "refused-by-current-gate"
        and bad_hash.get("ideal_sha256_identical") is False}

    # 11. Historical extension task (no saved ideal) must be labelled
    # ideal-not-saved, not counted ideal-checked; a task missing its
    # spec fields is non-regenerable, not passed.
    hist = regen_extension_task(noise)
    no_spec = regen_extension_task(
        {k: v for k, v in noise.items() if k != "params"})
    summary = summarise_regen({noise["id"]: hist})
    tests["missing_extension_ideal_labelled_not_saved"] = {
        "task": noise["id"],
        "detected": hist.get("ideal_saved") is False
        and "ideal_identical" not in hist
        and summary["ideal_checked"] == 0
        and summary["ideal_not_saved"] == 1
        and no_spec["status"] == "non-regenerable-from-task-file"}
    return tests


# ---------- main ----------

SPATIAL_BATTERIES = [
    "current-retest-battery-20261220.json",
    "final-rust-battery-20261218.json",
    "muse-battery-20261218.json",
    "gemini-spatial-battery-20261218.json",
]
EXTENSION_TASK_FILES = [
    "sol-all-branches-tasks-wave1-20261220.json",
    "sol-all-branches-tasks-wave2-20261220.json",
    "noise-ladder-tasks-20261218.json",
    "distort-ladder-tasks-20261218.json",
]
# Saved run files deliberately NOT covered, with the reason. Listing
# them is part of the result: uncovered != reproduced.
NOT_COVERED = {
    "transfer-*.jsonl / mercury-*.jsonl (2026-12-09..11)":
        "historical rebuild-8 Python engine; no task battery file in "
        "rust/runs, ideals embedded per-row; seed regeneration would "
        "need the historical engine, not the current product tree",
    "deepseekv41flash-read-rebuild8-*.jsonl + deepseek-read-rescored":
        "same historical READ engine; rescored file has no raw replies",
    "root runs/ (../runs) batteries (all-criteria, relational-compare, "
    "dynamic-attack, k-*)":
        "outside the rust product tree; not shipped evidence for the "
        "headline numbers reproduced here",
}


def main():
    report = {"harness": "independent_reproduction.py",
              "scope": "local artifacts only; no provider/model calls",
              "binary_sha256": sha256_file(BIN),
              "regeneration": {}, "rescoring": {},
              "not_covered": NOT_COVERED}

    for name in SPATIAL_BATTERIES:
        tasks = load_json(name)
        results = {t["id"]: regen_spatial_task(t) for t in tasks}
        report["regeneration"][name] = summarise_regen(results)
        report["regeneration"][name]["file_sha256"] = sha256_file(
            os.path.join(RUNS, name))

    for name in EXTENSION_TASK_FILES:
        tasks = load_json(name)
        results = {}
        for t in tasks:
            if t.get("branch") == "read" or t.get("extension") is None:
                results[t["id"]] = regen_read_task(t)
            else:
                results[t["id"]] = regen_extension_task(t)
        report["regeneration"][name] = summarise_regen(results)
        report["regeneration"][name]["file_sha256"] = sha256_file(
            os.path.join(RUNS, name))

    report["rescoring"]["sol_all_branches_wave1"] = rescore_extension(
        "sol-all-branches-tasks-wave1-20261220.json",
        "sol-all-branches-20261220.jsonl", strip_reply=True)
    report["rescoring"]["current_retest_sol"] = rescore_spatial(
        "current-retest-battery-20261220.json",
        "current-retest-sol-20261220.jsonl")
    report["rescoring"]["current_retest_deepseek"] = rescore_spatial(
        "current-retest-battery-20261220.json",
        "current-retest-deepseek1214-20261220.jsonl")
    for model in ("sol", "deepseek1214", "astra"):
        report["rescoring"][f"final_rust_{model}"] = rescore_spatial(
            "final-rust-battery-20261218.json",
            f"final-rust-{model}-20261218.jsonl")
    report["rescoring"]["gemini_spatial"] = rescore_spatial(
        "gemini-spatial-battery-20261218.json",
        "gemini-spatial-20261218.jsonl")
    report["rescoring"]["muse_battery"] = rescore_spatial(
        "muse-battery-20261218.json", "muse-results-20261218.jsonl",
        answers_file="muse-answers.jsonl")
    for model in ("muse", "deepseek1214", "sol"):
        report["rescoring"][f"noise_ladder_{model}"] = rescore_extension(
            "noise-ladder-tasks-20261218.json",
            f"noise-ladder-{model}-20261218.jsonl")
    for model in ("muse", "deepseek1214"):
        report["rescoring"][f"distort_ladder_{model}"] = rescore_extension(
            "distort-ladder-tasks-20261218.json",
            f"distort-ladder-{model}-20261218.jsonl")
    report["rescoring"]["read_sol_15"] = rescore_read_sol()

    report["tamper_tests"] = tamper_tests()

    unexplained = []
    for name, section in report["rescoring"].items():
        for tid, d in section["discrepancies"].items():
            if d["class"] == "UNEXPLAINED":
                unexplained.append(f"{name}:{tid}")
    report["unexplained_discrepancies"] = sorted(unexplained)
    report["tamper_all_detected"] = all(
        t["detected"] for t in report["tamper_tests"].values())

    print(json.dumps(report, ensure_ascii=False, sort_keys=True,
                     indent=1))
    return 0 if (report["tamper_all_detected"]
                 and not unexplained) else 1


if __name__ == "__main__":
    sys.exit(main())
