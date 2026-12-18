#!/usr/bin/env python3
"""REFERENCE implementation: shortcut-removed variant builder.

Status: REFERENCE ONLY, not the engine. The engine blue team has NOT
landed a variant generator (`engine/` contains no variant/shortcut
code as of 2026-12-09 ~04:05 EET); this file demonstrates the
construction on the current engine using only public engine APIs, so
the manager can see the pairs are real and checkable. When the engine
lands its own generator, the engine's output replaces this file's
output — re-verify the pairs against the engine's generator, do not
trust this reference.

What a shortcut-removed variant is (manager's design, MEMORY.md
2026-12-09: "shortcut-removed variants to expose memorization"):
the SAME task with its surface changed and its structure identical,
so a model that memorised the original's surface (symbols, wording,
order) cannot reuse it, while a model that truly plans is unaffected.

Construction (this reference):
1. SYMBOL/LETTER SHUFFLE: a derangement sigma of the task's alphabet
   (allowed_symbols), required to move every symbol that actually
   appears in the ideal drawing or the rules. Colours are NOT shuffled
   (the design says symbols/letters). sigma is applied consistently
   to: every ideal block's symbol, every symbol-valued rule parameter
   (count/percentage/mixed value(s) when target==symbol,
   equal_division values when target==symbol, adjacency first/second
   when of the form "symbol:X", position symbol), and the
   allowed_symbols tuple (as a set it is unchanged — sigma permutes
   the alphabet).
2. NEW SEED + TASK ID: the variant gets a fresh seed (1301/1304/1319
   for originals 301/304/319) and a task id recomputed exactly as
   `engine/drawing.py` computes it, so the variant is a first-class
   task, not a relabelled copy.
3. RULE RESTATEMENT — LIMITATION (recorded honestly): this reference
   does NOT restate rule sentences. `Task` stores rules in canonical
   sorted order and `textgen.prompt()` renders them in that order, so
   reordering rules has no effect on the prompt with the current
   engine. Genuine restatement (alternate sentence templates with
   identical semantics, `describe()` unchanged) is specified as a
   required engine function — see the prep doc §12. The variant's
   surface change here is the symbol shuffle (+ seed/id). Do not
   claim restatement was done until the engine provides it.
4. VERIFICATION (every variant must pass all of these, or it is not
   issued): the permuted ideal verifies 1.0 under the permuted rules
   (`validate_task_complete`); the permuted rule set is the sigma-image
   of the original rule set (checked rule by rule); the permuted ideal
   is the sigma-image of the original ideal (checked cell by cell);
   uniqueness is re-checked with `engine.uniqueness.check_uniqueness`
   and must match the original verdict; round-trip
   `check_round_trip` has 0 mismatches; the variant prompt is
   leak-free by the driver's leak check; the variant prompt differs
   from the original prompt (surface actually changed).

Drop metric (for the manager's run): run the original and its variant
as two separate calls (same model, same wrapper, fresh calls); drop =
original binary score - variant binary score, in {-1, 0, 1} per pair,
plus the rules-satisfied drop (original rules satisfied - variant rules
satisfied). Small drop (0) = planning survives the surface change;
drop 1 (solved original, failed variant) = shortcut-suspect — the
model's solve depended on the removed surface. Mean drop across pairs
is reported; a single pair is never a verdict by itself.

No live model calls, no network, no mock data: everything here is
computed from the engine.
"""

import json
import random
import sys

sys.path.insert(0, "/home/hatch/workspace/symbol-intelligence-2")

from engine.blocks import Block, Drawing
from engine.drawing import generate_task
from engine.program import Rule, rule_params, rule_sort_key
from engine import textgen, verify
from engine.textgen import check_round_trip, describe
from engine.uniqueness import check_uniqueness
from engine.verify import validate_task_complete


def _symbol_params_of(rule):
    """Parameter keys of `rule` whose values are symbols (not colours,
    numbers, directions, axes, coordinates)."""
    kind = rule.kind
    p = dict(rule.params)
    out = []
    if kind in ("count", "percentage"):
        if p.get("target") == "symbol":
            out.append("value")
    elif kind == "mixed":
        if p.get("target") == "symbol":
            out += ["value1", "value2"]
    elif kind == "equal_division":
        if p.get("target") == "symbol":
            out.append("values")  # comma-joined list
    elif kind in ("adjacency_ban", "adjacency_require"):
        for k in ("first", "second"):
            if p.get(k, "").startswith("symbol:"):
                out.append(k)
    elif kind == "position":
        out.append("symbol")
    return out


def _apply_sigma_to_rule(rule, sigma):
    p = dict(rule.params)
    for k in _symbol_params_of(rule):
        if k == "values":
            p[k] = ",".join(sigma[v] for v in p[k].split(","))
        elif k in ("first", "second"):
            _, _, sym = p[k].partition("symbol:")
            p[k] = "symbol:" + sigma[sym]
        else:
            p[k] = sigma[p[k]]
    return Rule(rule.kind, rule_params(rule.kind, **p))


def _used_symbols(task):
    used = {b.symbol for b in task.ideal.filled_cells()}
    for r in task.rules:
        p = dict(r.params)
        for k in _symbol_params_of(r):
            if k == "values":
                used.update(p[k].split(","))
            elif k in ("first", "second"):
                used.add(p[k].split("symbol:")[1])
            else:
                used.add(p[k])
    return used


def build_variant(task, variant_seed):
    """Build the shortcut-removed variant of `task`. Returns
    (variant_task, report_dict). Raises on any failed check."""
    rng = random.Random(variant_seed)
    alphabet = list(task.allowed_symbols)
    used = _used_symbols(task)
    # Derangement of the alphabet that moves every used symbol.
    for _ in range(200):
        perm = alphabet[:]
        rng.shuffle(perm)
        sigma = dict(zip(alphabet, perm))
        if all(sigma[s] != s for s in used):
            break
    else:
        raise RuntimeError(f"no derangement moving used symbols {sorted(used)}")
    # Permuted ideal.
    blocks = [Block(x=b.x, y=b.y, color=b.color, symbol=sigma[b.symbol])
              for b in task.ideal.filled_cells()]
    ideal = Drawing.from_cells(task.width, task.height, blocks)
    # Permuted rules.
    rules = tuple(sorted((_apply_sigma_to_rule(r, sigma) for r in task.rules),
                         key=rule_sort_key))
    # Permuted alphabet (same set, permuted order/content mapping).
    new_symbols = tuple(sigma[s] for s in task.allowed_symbols)
    kinds_part = "-".join(sorted({r.kind for r in rules}))
    uniq_part = "U" if task.unique else "N"
    task_id = f"T{variant_seed:08x}-{task.shape_kind}-{kinds_part}-{uniq_part}"
    variant = __import__("engine.program", fromlist=["Task"]).Task(
        task_id=task_id, seed=variant_seed, width=task.width,
        height=task.height, shape_kind=task.shape_kind,
        symbol_mode=task.symbol_mode, allowed_symbols=new_symbols,
        allowed_colors=task.allowed_colors, rules=rules, ideal=ideal,
        unique=task.unique, uniqueness_method="variant-of-" + task.task_id,
        uniqueness_detail="symbol-permuted variant; uniqueness re-checked, see report",
        position_rule_fraction=task.position_rule_fraction,
        global_only_unique=task.global_only_unique)
    variant.description = describe(variant)
    variant.prompt = textgen.prompt(variant)
    # --- verification ---
    report = {"original_seed": task.seed, "variant_seed": variant_seed,
              "original_task_id": task.task_id, "variant_task_id": task_id,
              "sigma": sigma, "used_symbols": sorted(used)}
    # 1. ideal is the sigma-image of the original ideal, cell by cell.
    assert all(
        (variant.ideal.at(x, y) is None) == (task.ideal.at(x, y) is None)
        and (variant.ideal.at(x, y) is None or
             (variant.ideal.at(x, y).color == task.ideal.at(x, y).color and
              variant.ideal.at(x, y).symbol == sigma[task.ideal.at(x, y).symbol]))
        for y in range(task.height) for x in range(task.width)), "ideal is not sigma-image"
    # 2. rules are the sigma-image of the original rules.
    assert sorted((_apply_sigma_to_rule(r, sigma) for r in task.rules),
                  key=rule_sort_key) == list(rules), "rules are not sigma-image"
    # 3. ideal verifies under the variant rules.
    validate_task_complete(variant)
    report["ideal_verifies"] = verify.verify_drawing(variant, variant.ideal).result
    # 4. uniqueness re-checked on the variant rule set.
    rep = check_uniqueness(list(rules), ideal, task.width, task.height,
                           new_symbols, task.allowed_colors)
    report["uniqueness_recheck"] = {"unique": rep.unique, "method": rep.method,
                                    "detail": rep.detail,
                                    "matches_original": rep.unique == task.unique}
    assert rep.unique == task.unique, "uniqueness verdict changed under permutation"
    # 5. round-trip.
    rt = check_round_trip([variant])
    report["round_trip_mismatches"] = rt["mismatches"]
    assert rt["mismatches"] == 0, rt["details"]
    # 6. leak check on the variant prompt (driver's rule).
    ideal_rows = list(verify.format_drawing(variant.ideal))
    canon = describe(variant)
    hits = [r for r in ideal_rows if r in variant.prompt] + \
           [ln for ln in canon.splitlines() if ln and ln in variant.prompt and ln != "END"]
    report["leak_hits"] = hits
    assert not hits, hits
    # 7. surface actually changed.
    report["prompt_differs"] = variant.prompt != task.prompt
    assert variant.prompt != task.prompt, "variant prompt identical to original"
    report["rules"] = len(rules)
    report["restatement"] = "NOT DONE (reference limitation — see module docstring)"
    return variant, report


def main():
    out = []
    for seed, w, h, vse in [(301, 5, 5, 1301), (304, 5, 5, 1304), (319, 7, 7, 1319)]:
        task = generate_task(seed=seed, width=w, height=h)
        variant, rep = build_variant(task, vse)
        rep["variant_rules"] = len(variant.rules)
        rep["variant_shape"] = variant.shape_kind
        rep["variant_mode"] = variant.symbol_mode
        out.append(rep)
        print(json.dumps(rep, ensure_ascii=False), flush=True)
    json.dump(out, open(
        "/home/hatch/workspace/symbol-intelligence-2/research/shortcut-variants-round3.json",
        "w"), indent=1, ensure_ascii=False)
    print("VARIANTS OK: 3/3", flush=True)


if __name__ == "__main__":
    main()
