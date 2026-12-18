#!/usr/bin/env python3
"""Python-vs-Rust equivalence battery for the NEW modules:
engine/custom.py (custom-question input) and
engine/compositional.py (compositional semantic generator),
ported to rust/crates/engine-text/src/custom.rs + compositional.rs.

Custom: >=20 specs (number/word/letter/free_text/multi-part/
Arabic/mixed/punctuation/explicit-grid/symbols/leak-allowed,
plus rejection cases comparing error presence). Compositional:
>=30 seeds. For every generated task both sides must agree
exactly on prompt, ideal_rows, unique, dimensions, ids,
candidates/parts, and on verdicts (classification, verdict,
semantic/decoded, per-part diagnostics) for the ideal answer
and a 1-cell mutant.

Axes/complexity: included only if their Rust modules have
landed (non-placeholder) AND expose a CLI; at writing time they
are placeholders from another worker, so this script reports
them as not-present rather than inventing an interface.

Prints exact match counts per field; exit nonzero on mismatch.
Build first (cargo build in rust/). Binary override:
SYMBOL_ENGINE_BIN env var.
"""

import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = HERE  # repo root: engine/ lives beside this script
sys.path.insert(0, ROOT)

from engine.compositional import generate_compositional_task  # noqa: E402
from engine.custom import CustomSpecError, generate_custom_task  # noqa: E402

BIN = os.environ.get(
    "SYMBOL_ENGINE_BIN",
    os.path.join(HERE, "target", "debug", "symbol-engine"))


def run_rust(args, stdin_text=None):
    proc = subprocess.run(
        [BIN] + args, input=stdin_text, capture_output=True, text=True)
    return proc


def mutant(rows):
    grid = [list(r) for r in rows]
    for y, row in enumerate(grid):
        for x, ch in enumerate(row):
            if ch != ".":
                grid[y][x] = "."
                return "\n".join("".join(r) for r in grid)
    grid[0][0] = "+"
    return "\n".join("".join(r) for r in grid)


CUSTOM_VALID = [
    {"question": "What is six times seven?", "answer": "42",
     "answer_type": "number"},
    {"question": "What is three minus ten?", "answer": -7,
     "answer_type": "number"},
    {"question": "What is three halves as a decimal?", "answer": "1.50",
     "answer_type": "number"},
    {"question": "Which letter follows A?", "answer": "b",
     "answer_type": "letter"},
    {"question": "Draw the Arabic letter ya isolated.",
     "answer": "ي", "answer_type": "letter", "scale": 1},
    {"question": "What greeting starts a program?",
     "answer": "HELLO", "answer_type": "word",
     "candidates": ["WORLD", "ENGINE"]},
    {"question": "What is the Arabic word for peace?",
     "answer": "سلام", "answer_type": "word", "scale": 1},
    {"question": "What is the German word for water?",
     "answer": "WASSER", "answer_type": "word", "scale": 1},
    {"question": "Greet the planet in two words.",
     "answer": "HELLO WORLD", "answer_type": "free_text", "scale": 1},
    {"question": "Two night-sky words, one per line.",
     "answer": "STAR\nMOON", "answer_type": "free_text", "scale": 1},
    {"question": "Arabic greeting and light, two words.",
     "answer": "سلام نور", "answer_type": "free_text", "scale": 1},
    {"question": "Greet, then the Arabic word for peace.",
     "answer": "HELLO سلام", "answer_type": "free_text", "scale": 1},
    {"question": "Ask, then exclaim the answer to everything.",
     "answer": "WHAT? 42!", "answer_type": "free_text", "scale": 1},
    {"question": "What shines at night?", "answer": "STAR",
     "answer_type": "word", "width": 40, "height": 20, "scale": 1},
    {"question": "Draw the Arabic letter tha isolated.",
     "answer": "ث", "answer_type": "letter", "scale": 1,
     "symbol": "=", "dot_symbol": "-"},
    {"question": "How many days in a week?", "answer": "7",
     "answer_type": "number", "public_count": False},
    {"question": "Is the greeting HELLO?", "answer": "HELLO",
     "answer_type": "word", "allow_answer_in_question": True,
     "scale": 1},
    {"question": "Name it, then count its points.",
     "parts": [{"answer": "STAR", "answer_type": "word",
                "role": "name"},
               {"answer": "5", "answer_type": "number",
                "relation": "below", "role": "points"}],
     "connect": True, "scale": 1},
    {"question": "Arabic greeting beside its English counterpart.",
     "parts": [{"answer": "سلام", "answer_type": "word"},
               {"answer": "PEACE", "answer_type": "word",
                "relation": "right"}],
     "scale": 1},
    {"question": "Letter, word above it, number left of the word.",
     "parts": [{"answer": "Q", "answer_type": "letter"},
               {"answer": "LOGIC", "answer_type": "word",
                "relation": "above"},
               {"answer": "99", "answer_type": "number",
                "relation": "left"}],
     "scale": 1},
    {"question": "Name and count, with alternatives.",
     "parts": [{"answer": "MOON", "answer_type": "word"},
               {"answer": "3", "answer_type": "number",
                "relation": "below"}],
     "candidates": [["SUN", "4"], ["STAR", "5"]],
     "scale": 1},
    {"question": "What is six times seven, roughly?",
     "answer": "42", "answer_type": "number",
     "candidates": ["41", "43"]},
    {"question": "Three machine words in a narrow grid.",
     "answer": "HELLO WORLD ENGINE", "answer_type": "free_text",
     "width": 50, "height": 40, "scale": 1},
    {"question": "Which letter is a grade below B?",
     "answer": "C", "answer_type": "letter", "symbol": "*",
     "scale": 1},
]

CUSTOM_INVALID = [
    {"question": "Is the answer HELLO?", "answer": "hello",
     "answer_type": "word"},
    {"question": "Pick one", "answer": "42", "answer_type": "number",
     "candidates": ["042"]},
    {"question": "A French drink?", "answer": "CAFÉ",
     "answer_type": "word"},
    {"question": "Q?", "answer": "42", "answer_type": "number",
     "bogus": 1},
    {"question": "Q?", "answer": "42"},
    {"question": "Mixed token?", "answer": "سلامA",
     "answer_type": "word"},
    {"question": "One part only?",
     "parts": [{"answer": "STAR", "answer_type": "word"}]},
    {"question": "Name and count?",
     "parts": [{"answer": "MOON", "answer_type": "word"},
               {"answer": "3", "answer_type": "number",
                "relation": "below"}],
     "candidates": [["SUN"]]},
    {"question": "Too big?", "answer": "HELLO", "answer_type": "word",
     "width": 10, "height": 10, "scale": 2},
    {"question": "Bad symbol?", "answer": "42",
     "answer_type": "number", "symbol": "A"},
    {"question": "Scientific?", "answer": "1e3",
     "answer_type": "number"},
    {"question": "Connect single?", "answer": "42",
     "answer_type": "number", "connect": True},
]


class Checker:
    def __init__(self):
        self.matches = {}
        self.totals = {}
        self.mismatches = []

    def check(self, field, label, py, rs):
        self.totals[field] = self.totals.get(field, 0) + 1
        if py == rs:
            self.matches[field] = self.matches.get(field, 0) + 1
        else:
            self.mismatches.append(
                f"{label}: {field} python={py!r:.300} rust={rs!r:.300}")


def custom_battery(chk):
    for idx, spec in enumerate(CUSTOM_VALID):
        label = f"custom[{idx}] {spec.get('answer', spec.get('parts'))!r:.60}"
        py = generate_custom_task(spec)
        ideal = "\n".join(py.ideal_plain_rows())
        answers = [ideal, mutant(py.ideal_plain_rows())]
        proc = run_rust(["custom"], json.dumps(
            {"spec": spec, "answers": answers}, ensure_ascii=False))
        chk.check("custom.generated", label, True, proc.returncode == 0)
        if proc.returncode != 0:
            chk.mismatches.append(f"{label}: rust error {proc.stderr}")
            continue
        rs = json.loads(proc.stdout)
        chk.check("custom.task_id", label, py.task.task_id, rs["task_id"])
        chk.check("custom.seed", label, py.task.seed, rs["seed"])
        chk.check("custom.width", label, py.task.width, rs["width"])
        chk.check("custom.height", label, py.task.height, rs["height"])
        chk.check("custom.unique", label, py.task.unique, rs["unique"])
        chk.check("custom.answer_text", label, py.answer_text,
                  rs["answer_text"])
        chk.check("custom.candidates", label, list(py.candidates),
                  rs["candidates"])
        chk.check("custom.bbox", label, list(py.bbox), rs["bbox"])
        chk.check("custom.part_bboxes", label,
                  [list(b) for b in py.part_bboxes], rs["part_bboxes"])
        chk.check("custom.filled", label, py.ideal.n_filled,
                  rs["filled"])
        chk.check("custom.ideal_rows", label,
                  list(py.ideal_plain_rows()), rs["ideal_rows"])
        chk.check("custom.prompt", label, py.prompt, rs["prompt"])
        chk.check("custom.prompt_style", label, py.prompt_style,
                  rs["prompt_style"])
        chk.check("custom.leak_allowed", label, py.leak_allowed,
                  rs["leak_allowed"])
        chk.check("custom.description", label, py.task.description,
                  rs["description"])
        for kind, answer, rs_v in zip(
                ("ideal", "mutant"), answers, rs["verdicts"]):
            py_v = py.verify_custom_answer(answer)
            vlabel = f"{label} {kind}"
            chk.check(f"custom.{kind}.classification", vlabel,
                      py_v["classification"], rs_v["classification"])
            chk.check(f"custom.{kind}.verdict", vlabel,
                      py_v["verdict"], rs_v["verdict"])
            chk.check(f"custom.{kind}.semantic_correct", vlabel,
                      py_v["semantic_correct"],
                      rs_v["semantic_correct"])
            chk.check(f"custom.{kind}.decoded_text", vlabel,
                      py_v["decoded_text"], rs_v["decoded_text"])
            chk.check(f"custom.{kind}.decode_distance", vlabel,
                      py_v["decode_distance"], rs_v["decode_distance"])
            py_parts = [{**p, "bbox": list(p["bbox"])}
                        for p in py_v["parts"]]
            chk.check(f"custom.{kind}.parts", vlabel, py_parts,
                      rs_v["parts"])
            chk.check(f"custom.{kind}.content_score", vlabel,
                      py_v["write"]["content_score"],
                      rs_v["write"]["content_score"])
            chk.check(f"custom.{kind}.form_score", vlabel,
                      py_v["write"]["form_score"],
                      rs_v["write"]["form_score"])

    for idx, spec in enumerate(CUSTOM_INVALID):
        label = f"custom-invalid[{idx}]"
        try:
            generate_custom_task(spec)
            py_error = False
        except CustomSpecError:
            py_error = True
        proc = run_rust(["custom"], json.dumps(spec, ensure_ascii=False))
        chk.check("custom.rejected", label, py_error,
                  proc.returncode != 0)


def compositional_battery(chk):
    seeds = list(range(30)) + [100, 2026]
    for seed in seeds:
        label = f"compositional seed={seed}"
        py = generate_compositional_task(seed)
        ideal = "\n".join(py.plain_rows())
        answers = [ideal, mutant(py.plain_rows())]
        proc = run_rust(
            ["compositional", "--seed", str(seed), "--answers-stdin"],
            json.dumps(answers))
        chk.check("comp.generated", label, True, proc.returncode == 0)
        if proc.returncode != 0:
            chk.mismatches.append(f"{label}: rust error {proc.stderr}")
            continue
        rs = json.loads(proc.stdout)
        chk.check("comp.task_id", label, py.task.task_id, rs["task_id"])
        chk.check("comp.width", label, py.task.width, rs["width"])
        chk.check("comp.height", label, py.task.height, rs["height"])
        chk.check("comp.unique", label, py.task.unique, rs["unique"])
        chk.check("comp.filled", label, py.ideal.n_filled, rs["filled"])
        chk.check("comp.ideal_rows", label, list(py.plain_rows()),
                  rs["ideal_rows"])
        chk.check("comp.prompt", label, py.prompt, rs["prompt"])
        chk.check("comp.description", label, py.task.description,
                  rs["description"])
        py_parts = [{
            "index": p.index, "kind": p.kind, "request": p.request,
            "answer_text": p.answer_text, "relation": p.relation,
            "anchor": p.anchor, "anchor2": p.anchor2,
            "symbol": p.symbol, "dot_symbol": p.dot_symbol,
            "language": p.language, "bbox": list(p.bbox),
            "inner_bbox": list(p.inner_bbox) if p.inner_bbox else None,
        } for p in py.parts]
        chk.check("comp.parts", label, py_parts, rs["parts"])
        for kind, answer, rs_v in zip(
                ("ideal", "mutant"), answers, rs["verdicts"]):
            py_v = py.verify_compositional_answer(answer).to_dict()
            vlabel = f"{label} {kind}"
            for field in ("verdict", "content_score", "form_score",
                          "error_rate", "wrong_parts", "per_part",
                          "form_issues"):
                chk.check(f"comp.{kind}.{field}", vlabel,
                          py_v[field], rs_v[field])


def axes_complexity_note():
    notes = []
    for name in ("axes", "complexity"):
        path = os.path.join(HERE, "src", f"{name}.rs")
        if not os.path.exists(path):
            notes.append(f"{name}: rust module absent, skipped")
        elif "PLACEHOLDER" in open(path, encoding="utf-8").read():
            notes.append(f"{name}: rust module is a placeholder "
                         f"(other worker), skipped")
        else:
            notes.append(f"{name}: rust module present but no CLI "
                         f"contract known to this script, skipped")
    return notes


def main():
    if not os.path.exists(BIN):
        print(f"binary not found: {BIN} (cargo build in rust/ first)")
        return 2
    chk = Checker()
    custom_battery(chk)
    compositional_battery(chk)
    for note in axes_complexity_note():
        print(note)
    print(f"custom specs: {len(CUSTOM_VALID)} valid + "
          f"{len(CUSTOM_INVALID)} rejection; compositional seeds: 32")
    ok = True
    for field in sorted(chk.totals):
        m, t = chk.matches.get(field, 0), chk.totals[field]
        print(f"{field}: {m}/{t}")
        if m != t:
            ok = False
    if chk.mismatches:
        print(f"\n{len(chk.mismatches)} mismatch(es):")
        for line in chk.mismatches[:40]:
            print(" ", line)
    print("EQUIVALENCE", "PASS" if ok and not chk.mismatches else "FAIL")
    return 0 if ok and not chk.mismatches else 1


if __name__ == "__main__":
    sys.exit(main())
