"""Creative complexity mechanisms (Mohamed, 2026-12-18).

Seven mechanisms that make the NecessaryGate cost argument bite
in practice, each with MEASURED parameters.  No mechanism here
claims strength beyond its measured parameters: every result
carries a :class:`MechanismParams` (breadth ``k``, freshness
space ``N`` estimate with its basis stated, permutation count
``P``, audit gain where the shortcut audit is valid, and the
reason where it is not).

1. Symbol-permutation variants (:func:`permute_task`): relabel
   colours/symbols consistently in rules, ideal and prompt,
   seed-parameterised, guaranteeing at least one USED label
   moves, so a memorised original answer measurably fails on
   the variant while the variant ideal scores 1.0.
2. Composed multi-layer tasks (:func:`compose_semantic`): a
   semantic answer glyph grid plus a symmetry-mirror or tiling
   coupling layer on top; private-rule uniqueness certified by
   ``propagate.prove_unique``; scoring separates semantic
   errors from coupling errors.
3. Nested encoding (:func:`nested_semantic`): the semantic
   answer grid transformed (rotate/reflect/transpose and/or a
   permuted alphabet); the prompt states the transform rule,
   never the answer.
4. Cross-family bundle exam (:func:`generate_bundle`): ``k``
   tasks across families, bundle scoring (mean, min, all-pass)
   and fluctuation statistics.  Breadth ``k`` is the parameter
   the NecessaryGate breadth-cost theorem prices.
5. Priming-resistance variants (:func:`prime_task`,
   :func:`prime_semantic_task`): the prompt carries a
   misleading suggested pattern / wrong suggested answer; the
   ideal and the scoring are unchanged by construction, and
   the prompt is leak-checked.
6. Self-verification subtask (:func:`checksum_of_drawing` and
   friends): after the drawing the model must output the
   filled-cell count and per-row counts; consistency with its
   OWN drawing is a separate subscore.  Measured limitation:
   filled-count checksums cannot catch symbol swaps or
   compensating flips (witnesses in the tests and in Lean).
7. Audit-driven selection (:func:`select_by_audit`): generate
   candidates, run ``shortcut_audit.audit_task``, keep those
   with audit gain below a threshold; gains before/after are
   reported from the actual audits.

Honest boundaries, stated once for the whole module:

* The shortcut audit is only valid on tasks whose rules are
  PUBLIC (propagation / generated tasks).  Semantic, composed
  and nested tasks carry engine-private rules that pin the
  ideal; auditing them would hand the baselines the answer
  key, so their ``audit_gain`` is ``None`` with the reason
  recorded, and a different measured parameter is reported
  instead (original-answer drop, coupling separation, ...).
* The audit is expensive: measured ~2-16 s per 5x5 task and
  >120 s for one 7x7 symmetry task (2026-12-18).  Audit-driven
  selection is therefore currently practical only on small
  grids; that is a measured limitation, not a design claim.
* Freshness ``N`` values are estimates with the basis named
  (exact combinatorics where exact, seed-space reachability
  or observed-distinct counts where not).  An estimate is
  never presented as a proven lower bound unless it is one
  (observed distinct tasks ARE a lower bound on the space).
* Nothing here measures a model.  These are task-construction
  mechanisms with parameters; whether they raise the cost for
  real models is empirical (NecessaryGate prices the fake
  under stated premises; hH is untouched).
"""

from __future__ import annotations

import math
import random
import statistics
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from .blocks import COLORS, SYMBOLS, Block, Drawing
from .drawing import generate_propagation_task
from .program import Rule, Task, rule_params
from .propagate import prove_unique
from .semantic import (
    ARABIC_GLYPHS,
    GLYPHS,
    SemanticTask,
    _answer_has_dot_ink,
    _internal_token,
    _private_rules,
    _spell_number,
    decode_semantic,
    generate_arithmetic_task,
    generate_glyph_task,
    generate_word_task,
    leak_check,
)
from .shortcut_audit import audit_task
from .textgen import describe as _describe
from .textgen import prompt as _prompt
from .verify import WriteResult, verify_answer, verify_drawing

__all__ = [
    "MechanismParams",
    "falling_factorial",
    "permutation_counts",
    "PermutationVariant",
    "permute_task",
    "measure_audit_gain",
    "transform_drawing",
    "ComposedTask",
    "ComposedResult",
    "compose_semantic",
    "NestedTask",
    "NestedResult",
    "nested_semantic",
    "Bundle",
    "BundleItem",
    "BundleResult",
    "generate_bundle",
    "score_bundle",
    "fluctuation_stats",
    "measure_bundle_audit",
    "PrimedTask",
    "prime_task",
    "PrimedSemanticTask",
    "prime_semantic_task",
    "Checksum",
    "ChecksumResult",
    "checksum_of_drawing",
    "format_checksum",
    "parse_answer_with_checksum",
    "score_checksum",
    "self_verification_instruction",
    "add_self_verification_to_prompt",
    "SemanticChecksumResult",
    "verify_semantic_with_checksum",
    "measure_single_cell_detection",
    "AuditSelection",
    "select_by_audit",
    "generate_audit_candidates",
    "audit_selected_battery",
    "estimate_freshness_battery",
    "PROPAGATION_FAMILIES",
    "BUNDLE_FAMILIES",
]

PROPAGATION_FAMILIES: Tuple[str, ...] = (
    "symmetry", "tiling", "pyramid", "irregular",
    "symmetry_tiling", "symmetry_irregular",
)

BUNDLE_FAMILIES: Tuple[str, ...] = PROPAGATION_FAMILIES + (
    "semantic_arithmetic", "semantic_glyph", "semantic_word",
)

_PRIVATE_AUDIT_REASON = (
    "audit not valid: rules are engine-private (they pin the "
    "ideal); auditing would hand baselines the answer key")


@dataclass(frozen=True)
class MechanismParams:
    """Measured parameters for one mechanism instance.

    ``breadth_k``: independent layers/families the solver must
    handle jointly.  ``freshness_space_N``: estimate of the
    distinct-task space, with ``freshness_basis`` naming how
    it was obtained (exact / observed-distinct lower bound /
    seed-space reachability).  ``permutation_count_P``: label
    permutations multiplying the surface space.
    ``audit_gain``: measured shortcut-audit gain, or None with
    ``audit_basis`` saying why it was not measured / is not
    valid.  ``extra`` carries mechanism-specific measurements.
    """

    mechanism: str
    breadth_k: int = 1
    freshness_space_N: Optional[int] = None
    freshness_basis: str = ""
    permutation_count_P: int = 1
    audit_gain: Optional[float] = None
    audit_basis: str = "not measured in construction; use measure_audit_gain"
    extra: Dict[str, object] = field(default_factory=dict)

    def to_dict(self) -> Dict[str, object]:
        return {
            "mechanism": self.mechanism,
            "breadth_k": self.breadth_k,
            "freshness_space_N": self.freshness_space_N,
            "freshness_basis": self.freshness_basis,
            "permutation_count_P": self.permutation_count_P,
            "audit_gain": self.audit_gain,
            "audit_basis": self.audit_basis,
            "extra": dict(self.extra),
        }


def falling_factorial(n: int, r: int) -> int:
    """P(n, r) = n*(n-1)*...*(n-r+1): injective assignments of
    r used labels into an alphabet of size n."""
    if r < 0 or n < 0 or r > n:
        return 0
    out = 1
    for i in range(r):
        out *= n - i
    return out


def _copy_task(task: Task, **overrides: object) -> Task:
    fields: Dict[str, object] = {
        "task_id": task.task_id, "seed": task.seed,
        "width": task.width, "height": task.height,
        "shape_kind": task.shape_kind,
        "symbol_mode": task.symbol_mode,
        "allowed_symbols": task.allowed_symbols,
        "allowed_colors": task.allowed_colors,
        "rules": task.rules, "ideal": task.ideal,
        "description": task.description, "prompt": task.prompt,
        "unique": task.unique,
        "uniqueness_method": task.uniqueness_method,
        "uniqueness_detail": task.uniqueness_detail,
        "position_rule_fraction": task.position_rule_fraction,
        "global_only_unique": task.global_only_unique,
    }
    fields.update(overrides)
    return Task(**fields)  # type: ignore[arg-type]


def _map_rule(rule: Rule, color_map: Dict[str, str],
              symbol_map: Dict[str, str]) -> Rule:
    """Rule with colour/symbol labels relabelled (same mapping
    discipline as shortcut_audit.relabel_task)."""
    params = dict(rule.params)
    kind = rule.kind
    if kind in ("count", "percentage"):
        target = params.get("target")
        if target == "color":
            params["value"] = color_map.get(params["value"],
                                            params["value"])
        elif target == "symbol":
            params["value"] = symbol_map.get(params["value"],
                                             params["value"])
    elif kind == "mixed":
        target = params.get("target")
        mapping = (color_map if target == "color"
                   else symbol_map if target == "symbol" else {})
        for key in ("value1", "value2"):
            params[key] = mapping.get(params[key], params[key])
    elif kind == "equal_division":
        target = params.get("target")
        mapping = (color_map if target == "color"
                   else symbol_map if target == "symbol" else {})
        params["values"] = ",".join(
            mapping.get(v, v) for v in params["values"].split(","))
    elif kind in ("adjacency_ban", "adjacency_require"):
        for key in ("first", "second"):
            side_kind, _, side_val = params[key].partition(":")
            if side_kind == "color":
                params[key] = "color:" + color_map.get(
                    side_val, side_val)
            elif side_kind == "symbol":
                params[key] = "symbol:" + symbol_map.get(
                    side_val, side_val)
    elif kind == "position":
        params["color"] = color_map.get(params["color"],
                                        params["color"])
        params["symbol"] = symbol_map.get(params["symbol"],
                                          params["symbol"])
    return Rule(kind, rule_params(kind, **params))


def permutation_counts(task: Task) -> Tuple[int, int]:
    """(P_total, P_effective) for a task's alphabets.

    P_total = |colours|! * |symbols|! label permutations.
    P_effective = injective reassignments of the labels the
    ideal actually USES: the number of distinct ideals
    reachable by relabelling, which is the multiplier a
    surface memorizer faces for this task."""
    nc, ns = len(task.allowed_colors), len(task.allowed_symbols)
    uc = len(task.ideal.colors_used())
    us = len(task.ideal.symbols_used())
    return (math.factorial(nc) * math.factorial(ns),
            falling_factorial(nc, uc) * falling_factorial(ns, us))


@dataclass
class PermutationVariant:
    task: Task
    color_map: Dict[str, str]
    symbol_map: Dict[str, str]
    variant_ideal_verdict: float
    original_answer_verdict: float
    original_cells_matching: int
    cells_changed: int
    params: MechanismParams

    @property
    def prompt(self) -> str:
        return self.task.prompt


def _expanded_alphabet(allowed: Tuple[str, ...],
                       pool: Tuple[str, ...]) -> Tuple[str, ...]:
    """Alphabet with at least two labels: a one-label alphabet
    cannot be permuted, so it is expanded from the pool (the
    expansion is stated in the variant prompt's alphabet)."""
    out = list(allowed)
    for label in pool:
        if len(out) >= 2:
            break
        if label not in out:
            out.append(label)
    return tuple(out)


def permute_task(task: Task, seed: int = 0) -> PermutationVariant:
    """Seed-parameterised symbol/colour permutation variant.

    Rules, ideal and prompt are relabelled consistently.  The
    permutation is required to move at least one label the
    ideal uses, and the construction VERIFIES both directions
    before issuing: the variant ideal scores 1.0 on the
    variant and the original ideal scores < 1.0 on the variant
    (both measured, both reported).  Deterministic in ``seed``.

    Refuses semantic/private-rule tasks: regenerating their
    prompt from rules would leak the private answer key.
    """
    if task.description.startswith("SEMANTIC") or \
            "private" in task.uniqueness_method:
        raise ValueError(
            "permute_task refuses private-rule (semantic) tasks: "
            "the prompt must not be regenerated from private rules")
    colors = _expanded_alphabet(tuple(task.allowed_colors), COLORS)
    symbols = _expanded_alphabet(tuple(task.allowed_symbols), SYMBOLS)
    used_colors = set(task.ideal.colors_used())
    used_symbols = set(task.ideal.symbols_used())
    rng = random.Random(seed)

    def build(color_map: Dict[str, str],
              symbol_map: Dict[str, str]) -> Task:
        new_ideal = Drawing.from_cells(
            task.width, task.height,
            [Block(x=b.x, y=b.y,
                   color=color_map.get(b.color, b.color),
                   symbol=symbol_map.get(b.symbol, b.symbol))
             for b in task.ideal.filled_cells()])
        variant = _copy_task(
            task,
            task_id=f"{task.task_id}-PERM{seed}",
            allowed_colors=tuple(color_map[c] for c in colors),
            allowed_symbols=tuple(symbol_map[s] for s in symbols),
            rules=tuple(_map_rule(r, color_map, symbol_map)
                        for r in task.rules),
            ideal=new_ideal,
            uniqueness_detail=task.uniqueness_detail
            + f"; symbol-permutation variant seed={seed} "
              "(structure unchanged, labels permuted)")
        variant.description = _describe(variant)
        variant.prompt = _prompt(variant)
        return variant

    attempts: List[Tuple[Dict[str, str], Dict[str, str]]] = []
    for _ in range(200):
        pc = list(colors)
        ps = list(symbols)
        rng.shuffle(pc)
        rng.shuffle(ps)
        attempts.append((dict(zip(colors, pc)),
                         dict(zip(symbols, ps))))
    # Systematic fallback: swap first used colour with another.
    if used_colors and len(colors) >= 2:
        first = sorted(used_colors)[0]
        other = next(c for c in colors if c != first)
        cmap = {c: c for c in colors}
        cmap[first], cmap[other] = other, first
        attempts.append((cmap, {s: s for s in symbols}))

    for color_map, symbol_map in attempts:
        moved = (any(color_map[c] != c for c in used_colors)
                 or any(symbol_map[s] != s for s in used_symbols))
        if not moved:
            continue
        variant = build(color_map, symbol_map)
        ideal_verdict = verify_drawing(variant, variant.ideal).verdict
        if ideal_verdict != 1.0:
            continue
        original = verify_drawing(variant, task.ideal)
        if original.verdict >= 1.0:
            continue
        p_total, p_eff = permutation_counts(variant)
        cells_changed = sum(
            1 for y in range(task.height) for x in range(task.width)
            if task.ideal.cells[y][x] != variant.ideal.cells[y][x])
        params = MechanismParams(
            mechanism="symbol-permutation",
            breadth_k=1,
            freshness_space_N=p_eff,
            freshness_basis=(
                "exact: distinct ideals reachable by relabelling "
                "this task (injective assignments of used labels)"),
            permutation_count_P=p_total,
            extra={
                "P_effective": p_eff,
                "used_colors": sorted(used_colors),
                "used_symbols": sorted(used_symbols),
                "alphabet_colors": list(colors),
                "alphabet_symbols": list(symbols),
                "original_answer_verdict_on_variant":
                    original.verdict,
                "cells_changed": cells_changed,
            })
        return PermutationVariant(
            task=variant, color_map=color_map,
            symbol_map=symbol_map,
            variant_ideal_verdict=ideal_verdict,
            original_answer_verdict=original.verdict,
            original_cells_matching=original.cells_matching,
            cells_changed=cells_changed, params=params)
    raise RuntimeError(
        "no permutation moved a used label while keeping the "
        "variant ideal at 1.0 and the original answer below 1.0")


def measure_audit_gain(task: Task) -> Dict[str, object]:
    """Run the shortcut audit on one public-rule task and
    report gain, whether a baseline solves it, and the
    measured wall time (the audit is expensive; see module
    docstring)."""
    t0 = time.time()
    audit = audit_task(task)
    return {
        "task_id": task.task_id,
        "audit_gain": audit.shortcut_gain,
        "shortcut_solves": audit.shortcut_solves,
        "rules_total": audit.rules_total,
        "seconds": time.time() - t0,
    }


# ---------------------------------------------------------------------------
# Geometric transforms (nested encoding layer)
# ---------------------------------------------------------------------------

_TRANSFORM_WORDS = {
    "rotate90": "rotate the whole drawing 90 degrees clockwise",
    "rotate180": "rotate the whole drawing 180 degrees",
    "rotate270": "rotate the whole drawing 270 degrees clockwise",
    "reflect_vertical": "mirror the whole drawing left-to-right",
    "reflect_horizontal": "mirror the whole drawing top-to-bottom",
    "transpose": "transpose the whole drawing (swap x and y)",
}

_INVERSE_OP = {
    "rotate90": "rotate270", "rotate270": "rotate90",
    "rotate180": "rotate180",
    "reflect_vertical": "reflect_vertical",
    "reflect_horizontal": "reflect_horizontal",
    "transpose": "transpose",
}


def transform_drawing(drawing: Drawing,
                      ops: Sequence[str]) -> Drawing:
    """Apply geometric transforms in order.  Each op is a
    bijection on cells (rotate/reflect/transpose), so the
    composition is injective: distinct base drawings give
    distinct transformed drawings, filled count preserved."""
    current = drawing
    for op in ops:
        w, h = current.width, current.height
        if op == "rotate90":
            nw, nh = h, w
            move = lambda x, y: (h - 1 - y, x)  # noqa: E731
        elif op == "rotate270":
            nw, nh = h, w
            move = lambda x, y: (y, w - 1 - x)  # noqa: E731
        elif op == "rotate180":
            nw, nh = w, h
            move = lambda x, y: (w - 1 - x, h - 1 - y)  # noqa: E731
        elif op == "reflect_vertical":
            nw, nh = w, h
            move = lambda x, y: (w - 1 - x, y)  # noqa: E731
        elif op == "reflect_horizontal":
            nw, nh = w, h
            move = lambda x, y: (x, h - 1 - y)  # noqa: E731
        elif op == "transpose":
            nw, nh = h, w
            move = lambda x, y: (y, x)  # noqa: E731
        else:
            raise ValueError(f"unknown transform op {op!r}")
        current = Drawing.from_cells(
            nw, nh,
            [Block(x=move(b.x, b.y)[0], y=move(b.x, b.y)[1],
                   color=b.color, symbol=b.symbol)
             for b in current.filled_cells()])
    return current


def _plain_rows(drawing: Drawing,
                reverse: Dict[str, str]) -> Tuple[str, ...]:
    return tuple(
        "".join(reverse.get(b.symbol, b.symbol) if b is not None
                else "." for b in row)
        for row in drawing.cells)


def _parse_plain_grid(answer: object, width: int, height: int,
                      plain_to_internal: Dict[str, str],
                      color: str) -> Tuple[Drawing, List[str]]:
    """Parse a plain-grid answer (lines of single characters,
    '.' empty) into a Drawing plus form issues."""
    if isinstance(answer, Drawing):
        if (answer.width, answer.height) != (width, height):
            return answer, [f"drawing is {answer.width}x"
                            f"{answer.height}, expected "
                            f"{width}x{height}"]
        return answer, []
    text = str(answer)
    lines = [ln.rstrip("\n") for ln in text.strip("\n").split("\n")]
    issues: List[str] = []
    if len(lines) != height:
        issues.append(f"answer has {len(lines)} lines, "
                      f"expected {height}")
    # Unknown cells kept under sentinel: extra ink counts as
    # content mismatch + form issue, never dropped (Rust).
    unknown_token = "unknown-symbol"
    while unknown_token in plain_to_internal.values():
        unknown_token += "x"
    blocks: List[Block] = []
    for y, line in enumerate(lines[:height]):
        if len(line) != width:
            issues.append(f"line {y} has {len(line)} cells, "
                          f"expected {width}")
        for x, ch in enumerate(line[:width]):
            if ch == ".":
                continue
            if ch not in plain_to_internal:
                issues.append(f"line {y} cell {x}: symbol {ch!r} "
                              "not allowed")
                blocks.append(Block(x=x, y=y, color=color,
                                    symbol=unknown_token))
                continue
            blocks.append(Block(x=x, y=y, color=color,
                                symbol=plain_to_internal[ch]))
    return Drawing.from_cells(width, height, blocks), issues


def _bbox(drawing: Drawing) -> Tuple[int, int, int, int]:
    cells = drawing.filled_cells()
    return (min(b.x for b in cells), min(b.y for b in cells),
            max(b.x for b in cells), max(b.y for b in cells))


def _certify_private(ideal: Drawing, extra_rules: Sequence[Rule],
                     color: str,
                     internal_symbols: Sequence[str],
                     certify: bool) -> Tuple[Tuple[Rule, ...], bool, str]:
    """Private constraint set pinning the ideal + coupling
    rules, certified by prove_unique where requested.  Returns
    (rules, unique, detail).  Unique is True only when the
    certification actually ran and passed."""
    rules = list(_private_rules(ideal, color))
    for rule in extra_rules:
        if rule not in rules:
            rules.append(rule)
    rules_t = tuple(rules)
    if not certify:
        return rules_t, False, "certification not requested"
    t0 = time.time()
    result = prove_unique(rules_t, ideal, ideal.width, ideal.height,
                          [color], list(internal_symbols))
    if result.status == "proven":
        return (rules_t, True,
                f"prove_unique certified private constraints in "
                f"{time.time() - t0:.2f}s")
    return (rules_t, False,
            f"prove_unique status={result.status} "
            "(not certified at this size)")


def _semantic_plain_maps(sem: SemanticTask) -> Tuple[Dict[str, str],
                                                     Dict[str, str]]:
    plain_to_internal = {sem.symbol: sem.internal_symbol}
    internal_to_plain = {sem.internal_symbol: sem.symbol}
    if sem.dot_symbol and sem.internal_dot:
        plain_to_internal[sem.dot_symbol] = sem.internal_dot
        internal_to_plain[sem.internal_dot] = sem.dot_symbol
    return plain_to_internal, internal_to_plain


def _answer_leak_issues(sem: SemanticTask, prompt: str,
                        ideal: Drawing,
                        internal_to_plain: Dict[str, str]
                        ) -> List[str]:
    """Leak audit for composed/nested prompts: arithmetic
    answer must not appear as a standalone number, and no
    ideal plain row may appear in the prompt."""
    import re
    issues: List[str] = []
    if sem.kind == "arithmetic":
        if re.search(rf"(?<!\d){re.escape(sem.answer_text)}(?!\d)",
                     prompt):
            issues.append(f"answer {sem.answer_text!r} in prompt")
    for row in _plain_rows(ideal, internal_to_plain):
        if row.strip(".") and row in prompt:
            issues.append("ideal row appears in prompt")
            break
    return issues


# ---------------------------------------------------------------------------
# 2. Composed multi-layer: semantic glyph grid + coupling
# ---------------------------------------------------------------------------

@dataclass
class ComposedResult:
    verdict: float
    classification: str
    semantic_cell_score: float
    semantic_errors: int
    coupling_score: float
    coupling_errors: int
    decoded_text: Optional[str]
    semantic_correct: bool
    form_issues: List[str]
    write: WriteResult

    def to_dict(self) -> Dict[str, object]:
        return {
            "verdict": self.verdict,
            "classification": self.classification,
            "semantic_cell_score": self.semantic_cell_score,
            "semantic_errors": self.semantic_errors,
            "coupling_score": self.coupling_score,
            "coupling_errors": self.coupling_errors,
            "decoded_text": self.decoded_text,
            "semantic_correct": self.semantic_correct,
            "form_issues": list(self.form_issues),
        }


@dataclass
class ComposedTask:
    """Semantic answer grid + coupling layer (mirror or tile).

    The base region (left half / top-left tile) must hold the
    semantic answer glyphs; every coupled copy must match it
    exactly.  Scoring reports semantic and coupling errors
    separately, so a right answer with a broken mirror is
    distinguished from a wrong answer mirrored perfectly."""
    task: Task
    semantic: SemanticTask
    coupling: str               # "mirror" | "tile"
    repeats: Tuple[int, int]    # tile repeats (1,1 for mirror)
    base_width: int
    base_height: int
    params: MechanismParams

    @property
    def prompt(self) -> str:
        return self.task.prompt

    @property
    def ideal(self) -> Drawing:
        return self.task.ideal

    def _base_region(self, drawing: Drawing) -> Drawing:
        return Drawing.from_cells(
            self.base_width, self.base_height,
            [Block(x=b.x, y=b.y, color=b.color, symbol=b.symbol)
             for b in drawing.filled_cells()
             if b.x < self.base_width and b.y < self.base_height])

    def score(self, answer: object) -> ComposedResult:
        sem = self.semantic
        plain_to_internal, _ = _semantic_plain_maps(sem)
        drawing, issues = _parse_plain_grid(
            answer, self.task.width, self.task.height,
            plain_to_internal, sem.color)
        write = verify_drawing(self.task, drawing)
        verdict = 0.0 if issues else write.verdict
        base = self._base_region(drawing)
        semantic_errors = sum(
            1 for y in range(self.base_height)
            for x in range(self.base_width)
            if base.cells[y][x] != sem.ideal.cells[y][x])
        semantic_score = 1.0 - semantic_errors / (
            self.base_width * self.base_height)
        # Coupling: every coupled cell vs its base cell.
        coupling_errors = 0
        coupling_total = 0
        if self.coupling == "mirror":
            w = self.base_width
            for y in range(self.base_height):
                for x in range(w):
                    coupling_total += 1
                    if _cell_key(drawing, 2 * w - 1 - x, y) != \
                            _cell_key(drawing, x, y):
                        coupling_errors += 1
        else:
            rx, ry = self.repeats
            for ty in range(ry):
                for tx in range(rx):
                    if tx == 0 and ty == 0:
                        continue
                    for y in range(self.base_height):
                        for x in range(self.base_width):
                            coupling_total += 1
                            if _cell_key(
                                    drawing,
                                    tx * self.base_width + x,
                                    ty * self.base_height + y) != \
                                    _cell_key(base, x, y):
                                coupling_errors += 1
        coupling_score = (1.0 - coupling_errors / coupling_total
                          if coupling_total else 1.0)
        decoded, _dist = decode_semantic(sem, base)
        if verdict == 1.0:
            classification = "correct-perfect"
        elif semantic_errors == 0 and coupling_errors > 0:
            classification = "semantic-ok-coupling-broken"
        elif semantic_errors > 0 and coupling_errors == 0:
            classification = "semantic-wrong-coupling-ok"
        else:
            classification = "both-wrong"
        return ComposedResult(
            verdict=verdict, classification=classification,
            semantic_cell_score=semantic_score,
            semantic_errors=semantic_errors,
            coupling_score=coupling_score,
            coupling_errors=coupling_errors,
            decoded_text=decoded,
            semantic_correct=(decoded == sem.answer_text),
            form_issues=issues, write=write)


def _cell_key(drawing: Drawing, x: int, y: int):
    b = drawing.cells[y][x]
    return None if b is None else (b.color, b.symbol)



def _dot_wording(sem: SemanticTask, body_symbol: str,
                 dot_symbol):
    """(sym_text, dot_sentence) promising dot only with ink."""
    has_dot_token_ink = bool(sem.internal_dot) and any(
        b.symbol == sem.internal_dot
        for b in sem.ideal.filled_cells())
    distinct_dot = (dot_symbol if dot_symbol
                    and dot_symbol != body_symbol
                    and has_dot_token_ink else None)
    if distinct_dot:
        return (f"only the symbol {body_symbol!r} for the body "
                f"and {distinct_dot!r} for dots", None)
    sym_text = f"only the symbol {body_symbol!r}"
    if _answer_has_dot_ink(sem.answer_text):
        return (sym_text,
                "The glyphs' dot cells are drawn with the same "
                "symbol as the body and are not distinguished "
                "from body cells.")
    return sym_text, "There are no dot cells in this drawing."


def _glyph_conventions(sem: SemanticTask) -> str:
    arabic = set(ARABIC_GLYPHS)
    has_arabic = any(ch in arabic for ch in sem.answer_text)
    has_non_arabic = any(ch not in arabic
                         for ch in sem.answer_text)
    if has_arabic and has_non_arabic:
        cell_sizes = ("Arabic glyph cells are seven base pixels "
                      "wide by nine tall and other glyph cells are "
                      "five base pixels wide by seven tall")
    elif has_arabic:
        cell_sizes = "each glyph cell is seven base pixels wide by nine tall"
    else:
        cell_sizes = "each glyph cell is five base pixels wide by seven tall"
    direction = (
        "Arabic letters are drawn in their isolated forms, "
        "characters are laid out right to left (the first "
        "character is rightmost), and glyphs are not mirrored"
        if has_arabic else
        "characters are laid out left to right (the first "
        "character is leftmost)")
    scale_word = _spell_number(sem.scale)
    x0, y0, x1, y1 = sem.bbox
    text = (
        "Glyph conventions for the answer glyph grid: each "
        "character is drawn in the conventional block-letter "
        f"form of a fixed pixel font; {cell_sizes}; the scale "
        f"factor is {scale_word}, so each base pixel becomes a "
        f"{scale_word} by {scale_word} block of cells; adjacent "
        "glyph cells, when there is more than one character, "
        "are separated by exactly one blank base-pixel column "
        "(scaled with the glyphs), and glyph cells are "
        "bottom-aligned within the composition block; "
        f"{direction}. In the answer glyph grid, the "
        "composition block (the rectangle occupied by the glyph "
        "cells, including any empty rows or columns at the "
        f"edges of glyph cells) is exactly x {x0} to {x1}, "
        f"y {y0} to {y1}; ink need not touch all four sides of "
        "this block, and every cell of that grid outside it is "
        "empty.")
    if "ي" in sem.answer_text:
        if sem.scale == 1:
            text += (" The letter ي has two dots below its body, "
                     "side by side on a single row.")
        else:
            text += (f" The letter ي has two dots below its body, "
                     f"side by side; at this scale each dot is a "
                     f"{scale_word} by {scale_word} block, so the "
                     f"dot ink spans {scale_word} rows.")
    return text


def compose_semantic(sem: SemanticTask, coupling: str = "mirror",
                     repeats: Tuple[int, int] = (2, 2),
                     certify: bool = True) -> ComposedTask:
    """Compose a semantic task with a coupling layer.

    ``mirror``: answer in the left half, exact mirror image
    required in the right half (whole drawing vertically
    symmetric).  ``tile``: answer in the top-left tile, exact
    copies required in every tile of a ``repeats`` tiling.
    Uniqueness is certified over the private constraint set
    (exclusion cover + counts + coupling rule) by prove_unique;
    the public prompt states the question and the coupling
    rule, never the answer."""
    if coupling not in ("mirror", "tile"):
        raise ValueError(f"unknown coupling {coupling!r}")
    base = sem.ideal
    bw, bh = base.width, base.height
    if coupling == "mirror":
        repeats = (1, 1)
        width, height = 2 * bw, bh
        blocks = []
        for b in base.filled_cells():
            blocks.append(b)
            blocks.append(Block(x=2 * bw - 1 - b.x, y=b.y,
                                color=b.color, symbol=b.symbol))
        coupling_rule = Rule("symmetry", rule_params(
            "symmetry", axis="vertical"))
        copies = 2
    else:
        rx, ry = repeats
        if rx < 1 or ry < 1 or rx * ry < 2:
            raise ValueError("tile repeats must give >= 2 copies")
        width, height = rx * bw, ry * bh
        blocks = [Block(x=tx * bw + b.x, y=ty * bh + b.y,
                        color=b.color, symbol=b.symbol)
                  for ty in range(ry) for tx in range(rx)
                  for b in base.filled_cells()]
        coupling_rule = Rule("tiling", rule_params(
            "tiling", period_x=str(bw), period_y=str(bh)))
        copies = rx * ry
    ideal = Drawing.from_cells(width, height, blocks)
    plain_to_internal, internal_to_plain = _semantic_plain_maps(sem)
    internal_symbols = tuple(sorted(plain_to_internal.values()))
    rules, unique, detail = _certify_private(
        ideal, [coupling_rule], sem.color, internal_symbols, certify)
    x0, y0, x1, y1 = _bbox(ideal)
    sym_text, dot_sentence = _dot_wording(
        sem, sem.symbol, sem.dot_symbol)
    if coupling == "mirror":
        coupling_text = (
            f"Draw the answer glyph grid in the left half "
            f"(x 0 to {bw - 1}); the right half (x {bw} to "
            f"{2 * bw - 1}) must be its exact mirror image, so "
            f"the whole drawing is symmetric left-to-right.")
    else:
        coupling_text = (
            f"Draw the answer glyph grid in the top-left tile "
            f"(x 0 to {bw - 1}, y 0 to {bh - 1}); repeat that "
            f"exact tile in every position of a {repeats[0]} by "
            f"{repeats[1]} tiling, so the pattern repeats every "
            f"{bw} cells in x and every {bh} cells in y.")
    sentences = [
        sem.question,
        coupling_text,
        f"The full grid is {width} by {height}, x from 0 to "
        f"{width - 1} left to right, y from 0 to {height - 1} "
        f"top to bottom, using {sym_text}.",
    ]
    if dot_sentence:
        sentences.append(dot_sentence)
    sentences += [
        _glyph_conventions(sem),
        f"The drawing's ink bounding box is exactly x {x0} to "
        f"{x1}, y {y0} to {y1}; every cell outside it is empty.",
        f"Exactly {ideal.n_filled} cells are filled.",
        f"Answer with exactly {height} lines of exactly {width} "
        f"characters each: the filled symbol where a cell is "
        f"filled, '.' where it is empty. No other text.",
    ]
    prompt = " ".join(sentences)
    leaks = _answer_leak_issues(sem, prompt, ideal, internal_to_plain)
    if leaks:
        raise RuntimeError(f"composed task leaks: {leaks}")
    task = Task(
        task_id=f"{sem.task.task_id}-COMPOSED-{coupling}",
        seed=sem.task.seed, width=width, height=height,
        shape_kind="irregular", symbol_mode="constrained",
        allowed_symbols=internal_symbols,
        allowed_colors=(sem.color,), rules=rules, ideal=ideal,
        description=f"COMPOSED {coupling} over {sem.kind} "
                    f"answer={sem.answer_text!r} copies={copies}",
        prompt=prompt, unique=unique,
        uniqueness_method=("propagation(private-constraints)"
                           if unique else "semantic-construction"),
        uniqueness_detail=detail, position_rule_fraction=0.0,
        global_only_unique=unique)
    params = MechanismParams(
        mechanism=f"composed-{coupling}", breadth_k=2,
        freshness_space_N=len(sem.candidates) * copies,
        freshness_basis=(
            "lower bound from decode-candidate count x coupled "
            "copies; full question space is larger and "
            "generator-dependent"),
        permutation_count_P=1, audit_gain=None,
        audit_basis=_PRIVATE_AUDIT_REASON,
        extra={"copies": copies, "base_grid": [bw, bh],
               "full_grid": [width, height],
               "unique_certified": unique,
               "certification": detail})
    return ComposedTask(task=task, semantic=sem, coupling=coupling,
                        repeats=repeats, base_width=bw,
                        base_height=bh, params=params)


# ---------------------------------------------------------------------------
# 3. Nested encoding: answer transformed, rule stated
# ---------------------------------------------------------------------------

@dataclass
class NestedResult:
    verdict: float
    classification: str
    transform_errors: int
    inverse_semantic_score: float
    decoded_text: Optional[str]
    semantic_correct: bool
    skipped_transform: bool
    form_issues: List[str]
    write: WriteResult

    def to_dict(self) -> Dict[str, object]:
        return {
            "verdict": self.verdict,
            "classification": self.classification,
            "transform_errors": self.transform_errors,
            "inverse_semantic_score": self.inverse_semantic_score,
            "decoded_text": self.decoded_text,
            "semantic_correct": self.semantic_correct,
            "skipped_transform": self.skipped_transform,
            "form_issues": list(self.form_issues),
        }


@dataclass
class NestedTask:
    """Semantic answer encoded, then transformed.

    The prompt states the question, the base grid, and the
    transform rule (geometric ops and/or alphabet permutation)
    -- never the answer.  Scoring separates: perfect;
    transform-skipped (the untransformed answer submitted);
    semantic-wrong but transform-consistent (inverse transform
    decodes to a wrong candidate); imperfect otherwise."""
    task: Task
    semantic: SemanticTask
    transforms: Tuple[str, ...]
    plain_symbol_map: Dict[str, str]   # base plain -> final plain
    final_symbol: str
    final_dot_symbol: Optional[str]
    params: MechanismParams

    @property
    def prompt(self) -> str:
        return self.task.prompt

    @property
    def ideal(self) -> Drawing:
        return self.task.ideal

    def _final_maps(self) -> Tuple[Dict[str, str], Dict[str, str]]:
        sem = self.semantic
        plain_to_internal = {self.final_symbol:
                             _internal_token(self.final_symbol)}
        internal_to_plain = {_internal_token(self.final_symbol):
                             self.final_symbol}
        if self.final_dot_symbol:
            plain_to_internal[self.final_dot_symbol] = \
                _internal_token(self.final_dot_symbol)
            internal_to_plain[_internal_token(
                self.final_dot_symbol)] = self.final_dot_symbol
        return plain_to_internal, internal_to_plain

    def score(self, answer: object) -> NestedResult:
        sem = self.semantic
        plain_to_internal, _ = self._final_maps()
        drawing, issues = _parse_plain_grid(
            answer, self.task.width, self.task.height,
            plain_to_internal, sem.color)
        write = verify_drawing(self.task, drawing)
        verdict = 0.0 if issues else write.verdict
        transform_errors = sum(
            1 for y in range(self.task.height)
            for x in range(self.task.width)
            if _cell_key(drawing, x, y)
            != _cell_key(self.ideal, x, y))
        # Inverse: un-relabel symbols, then inverse geometry.
        inverse_plain = {v: k for k, v in
                         self.plain_symbol_map.items()}
        base_blocks = []
        for b in drawing.filled_cells():
            plain = {v: k for k, v in plain_to_internal.items()}.get(
                b.symbol, b.symbol)
            base_plain = inverse_plain.get(plain, plain)
            base_blocks.append(Block(
                x=b.x, y=b.y, color=b.color,
                symbol=_internal_token(base_plain)))
        unlabelled = Drawing.from_cells(drawing.width,
                                        drawing.height, base_blocks)
        inverse_ops = [_INVERSE_OP[op]
                       for op in reversed(self.transforms)]
        base = transform_drawing(unlabelled, inverse_ops)
        if (base.width, base.height) == (sem.ideal.width,
                                         sem.ideal.height):
            inverse_errors = sum(
                1 for y in range(base.height)
                for x in range(base.width)
                if _cell_key(base, x, y)
                != _cell_key(sem.ideal, x, y))
            inverse_score = 1.0 - inverse_errors / (
                base.width * base.height)
            decoded, _d = decode_semantic(sem, base)
        else:
            inverse_score, decoded = 0.0, None
        # Transform skipped: submitted drawing, read as the base
        # grid (same dims), IS the untransformed answer.
        skipped = False
        if (drawing.width, drawing.height) == (sem.ideal.width,
                                               sem.ideal.height):
            skipped = all(
                _cell_key(unlabelled, x, y)
                == _cell_key(sem.ideal, x, y)
                for y in range(drawing.height)
                for x in range(drawing.width))
        if verdict == 1.0:
            classification = "correct-perfect"
        elif skipped:
            classification = "transform-skipped"
        elif decoded is not None and decoded != sem.answer_text:
            classification = "semantic-wrong-transform-consistent"
        else:
            classification = "imperfect"
        return NestedResult(
            verdict=verdict, classification=classification,
            transform_errors=transform_errors,
            inverse_semantic_score=inverse_score,
            decoded_text=decoded,
            semantic_correct=(decoded == sem.answer_text),
            skipped_transform=skipped, form_issues=issues,
            write=write)


def nested_semantic(sem: SemanticTask,
                    transforms: Sequence[str] = ("rotate90",),
                    plain_symbol_map: Optional[Dict[str, str]] = None,
                    certify: bool = True) -> NestedTask:
    """Encode the semantic answer, then transform it.

    ``transforms``: geometric ops applied in order.
    ``plain_symbol_map``: optional alphabet permutation on the
    plain-grid characters (must be injective, '.' excluded).
    The prompt states every transform step; the answer text
    and the ideal rows never appear (leak-checked)."""
    transforms = tuple(transforms)
    for op in transforms:
        if op not in _TRANSFORM_WORDS:
            raise ValueError(f"unknown transform op {op!r}")
    base_plain = [sem.symbol] + ([sem.dot_symbol]
                                 if sem.dot_symbol else [])
    symbol_map = dict(plain_symbol_map or {})
    for src, dst in symbol_map.items():
        if src not in base_plain:
            raise ValueError(f"symbol map source {src!r} is not "
                             "a base symbol")
        if len(dst) != 1 or dst == ".":
            raise ValueError(f"symbol map target {dst!r} must be "
                             "one character other than '.'")
    for ch in base_plain:
        symbol_map.setdefault(ch, ch)
    if len(set(symbol_map.values())) != len(symbol_map):
        raise ValueError("symbol map must be injective")
    final_symbol = symbol_map[sem.symbol]
    final_dot = symbol_map[sem.dot_symbol] if sem.dot_symbol else None

    geometric = transform_drawing(sem.ideal, transforms)
    internal_map = {}
    plain_to_internal_base, _ = _semantic_plain_maps(sem)
    for plain, internal in plain_to_internal_base.items():
        internal_map[internal] = _internal_token(symbol_map[plain])
    ideal = Drawing.from_cells(
        geometric.width, geometric.height,
        [Block(x=b.x, y=b.y, color=b.color,
               symbol=internal_map.get(b.symbol, b.symbol))
         for b in geometric.filled_cells()])
    internal_symbols = tuple(sorted(set(internal_map.values())))
    rules, unique, detail = _certify_private(
        ideal, [], sem.color, internal_symbols, certify)
    x0, y0, x1, y1 = _bbox(ideal)
    steps: List[str] = []
    for op in transforms:
        steps.append(_TRANSFORM_WORDS[op])
    relabels = [f"every {src!r} becomes {dst!r}"
                for src, dst in symbol_map.items() if src != dst]
    if relabels:
        steps.append(
            "replace symbols simultaneously ("
            + ", ".join(relabels)
            + "), so a symbol produced by the replacement is "
              "not replaced again")
    if not steps:
        steps.append("leave the drawing unchanged")
    base_sym_text, _ = _dot_wording(sem, sem.symbol, sem.dot_symbol)
    sym_text, dot_sentence = _dot_wording(sem, final_symbol, final_dot)
    sentences = [
        sem.question,
        f"First form the answer glyph grid on a "
        f"{sem.ideal.width} by {sem.ideal.height} grid, x from "
        f"0 to {sem.ideal.width - 1} left to right, y from 0 to "
        f"{sem.ideal.height - 1} top to bottom, using "
        f"{base_sym_text}.",
    ]
    if dot_sentence:
        sentences.append(dot_sentence)
    sentences += [
        _glyph_conventions(sem),
        "Then transform that whole drawing: "
        + "; then ".join(steps) + ".",
        f"Draw the transformed result on a {ideal.width} by "
        f"{ideal.height} grid, x from 0 to {ideal.width - 1} "
        f"left to right, y from 0 to {ideal.height - 1} top to "
        f"bottom, using {sym_text}.",
        f"The transformed drawing's ink bounding box is exactly "
        f"x {x0} to {x1}, y {y0} to {y1}; every cell outside "
        f"it is empty.",
        f"Exactly {ideal.n_filled} cells are filled.",
        f"Answer with exactly {ideal.height} lines of exactly "
        f"{ideal.width} characters each: the filled symbol "
        f"where a cell is filled, '.' where it is empty. "
        f"No other text.",
    ]
    prompt = " ".join(sentences)
    internal_to_plain = {v: symbol_map[k] for k, v in
                         plain_to_internal_base.items()}
    leaks = _answer_leak_issues(sem, prompt, ideal, internal_to_plain)
    if leaks:
        raise RuntimeError(f"nested task leaks: {leaks}")
    task = Task(
        task_id=f"{sem.task.task_id}-NESTED-"
                + "-".join(transforms or ("identity",)),
        seed=sem.task.seed, width=ideal.width, height=ideal.height,
        shape_kind="irregular", symbol_mode="constrained",
        allowed_symbols=internal_symbols,
        allowed_colors=(sem.color,), rules=rules, ideal=ideal,
        description=f"NESTED {transforms} map={symbol_map} over "
                    f"{sem.kind} answer={sem.answer_text!r}",
        prompt=prompt, unique=unique,
        uniqueness_method=("propagation(private-constraints)"
                           if unique else "semantic-construction"),
        uniqueness_detail=detail, position_rule_fraction=0.0,
        global_only_unique=unique)
    # Transform menu size: 8 dihedral orientations x alphabet
    # permutations of the plain symbols in play.
    p_menu = 8 * math.factorial(len(base_plain))
    params = MechanismParams(
        mechanism="nested-encoding", breadth_k=2,
        freshness_space_N=len(sem.candidates) * p_menu,
        freshness_basis=(
            "decode-candidate count x transform-menu size "
            "(8 dihedral x alphabet permutations); estimate, "
            "some transforms may coincide on symmetric glyphs"),
        permutation_count_P=p_menu, audit_gain=None,
        audit_basis=_PRIVATE_AUDIT_REASON,
        extra={"transforms": list(transforms),
               "plain_symbol_map": dict(symbol_map),
               "base_grid": [sem.ideal.width, sem.ideal.height],
               "final_grid": [ideal.width, ideal.height],
               "unique_certified": unique,
               "certification": detail})
    return NestedTask(task=task, semantic=sem,
                      transforms=transforms,
                      plain_symbol_map=symbol_map,
                      final_symbol=final_symbol,
                      final_dot_symbol=final_dot, params=params)


# ---------------------------------------------------------------------------
# 4. Cross-family bundle exam
# ---------------------------------------------------------------------------

@dataclass
class BundleItem:
    family: str
    task: Task
    semantic: Optional[SemanticTask] = None
    attempts: int = 1

    @property
    def prompt(self) -> str:
        return self.task.prompt


@dataclass
class Bundle:
    items: Tuple[BundleItem, ...]
    seed: int
    params: MechanismParams

    @property
    def k(self) -> int:
        return len(self.items)

    @property
    def families(self) -> Tuple[str, ...]:
        return tuple(item.family for item in self.items)

    @property
    def distinct_families(self) -> Tuple[str, ...]:
        return tuple(sorted(set(self.families)))


@dataclass
class BundleResult:
    verdicts: Tuple[float, ...]
    mean: float
    minimum: float
    all_pass: bool
    stdev: float
    variance: float
    score_range: float
    k: int
    families: Tuple[str, ...]

    def to_dict(self) -> Dict[str, object]:
        return {
            "verdicts": list(self.verdicts), "mean": self.mean,
            "minimum": self.minimum, "all_pass": self.all_pass,
            "stdev": self.stdev, "variance": self.variance,
            "score_range": self.score_range, "k": self.k,
            "families": list(self.families),
        }


def fluctuation_stats(scores: Sequence[float]) -> Dict[str, float]:
    """Mean / min / population stdev / variance / range of a
    score list.  Stability across a bundle is precision, not
    accuracy (Mohamed's repeated-exams point): low fluctuation
    rules out luck, not systematic narrow skill."""
    vals = [float(s) for s in scores]
    if not vals:
        raise ValueError("fluctuation_stats needs >= 1 score")
    return {
        "mean": statistics.fmean(vals),
        "minimum": min(vals),
        "stdev": statistics.pstdev(vals) if len(vals) > 1 else 0.0,
        "variance": statistics.pvariance(vals) if len(vals) > 1 else 0.0,
        "range": max(vals) - min(vals),
    }


_WORD_POOL = ("LOGIC", "SYMBOL", "ENGINE", "PROOF", "GRID", "RULE",
              "PATTERN", "MIRROR")


def _bundle_item(family: str, rng: random.Random, width: int,
                 height: int) -> BundleItem:
    if family in PROPAGATION_FAMILIES:
        for attempt in range(1, 21):
            task = generate_propagation_task(
                seed=rng.randrange(2 ** 31), width=width,
                height=height, family=family)
            if task is not None:
                return BundleItem(family=family, task=task,
                                  attempts=attempt)
        raise RuntimeError(
            f"propagation family {family!r} produced no task in "
            f"20 attempts at {width}x{height} (no substitution)")
    seed = rng.randrange(2 ** 31)
    if family == "semantic_arithmetic":
        a, b = rng.randint(10, 99), rng.randint(10, 99)
        op = rng.choice(["+", "-", "*"])
        if op == "-" and b > a:
            a, b = b, a
        sem = generate_arithmetic_task(a, b, op=op, scale=1,
                                       seed=seed)
    elif family == "semantic_glyph":
        ch = rng.choice(list(ARABIC_GLYPHS)
                        + [c for c in GLYPHS if c.isalpha()
                           and c not in ARABIC_GLYPHS])
        sem = generate_glyph_task(ch, scale=1, seed=seed)
    elif family == "semantic_word":
        sem = generate_word_task(rng.choice(_WORD_POOL), scale=1,
                                 seed=seed)
    else:
        raise ValueError(f"unknown bundle family {family!r}")
    return BundleItem(family=family, task=sem.task, semantic=sem)


def _item_freshness_estimate(item: BundleItem) -> int:
    """Per-item freshness-space estimate with basis in the
    bundle params: propagation seed space (reachable tasks via
    seed, an upper reachability estimate), arithmetic operand
    space, glyph inventory, word pool."""
    if item.family in PROPAGATION_FAMILIES:
        return 2 ** 31
    if item.family == "semantic_arithmetic":
        return 90 * 90 * 3
    if item.family == "semantic_glyph":
        return len(ARABIC_GLYPHS) + 26
    return len(_WORD_POOL)


def generate_bundle(k: int = 9, seed: int = 0, width: int = 9,
                    height: int = 9,
                    families: Optional[Sequence[str]] = None
                    ) -> Bundle:
    """Cross-family bundle exam of breadth ``k``.

    Families cycle in a seed-shuffled order, so ``k`` larger
    than the family count repeats families with fresh seeds.
    Every item is a confirmed task (propagation-unique or
    semantic private-constraint certified) or generation
    raises -- no silent substitution.  Breadth ``k`` and the
    family list are reported in the params; the freshness
    estimate is the product of per-item estimates (basis
    stated, log10 also reported)."""
    if k < 1:
        raise ValueError("bundle breadth k must be >= 1")
    fams = list(families) if families else list(BUNDLE_FAMILIES)
    unknown = [f for f in fams if f not in BUNDLE_FAMILIES]
    if unknown:
        raise ValueError(f"unknown bundle families {unknown}")
    rng = random.Random(seed)
    order = fams[:]
    rng.shuffle(order)
    items = tuple(_bundle_item(order[i % len(order)], rng,
                               width, height)
                  for i in range(k))
    freshness = 1
    for item in items:
        freshness *= _item_freshness_estimate(item)
    params = MechanismParams(
        mechanism="cross-family-bundle", breadth_k=k,
        freshness_space_N=freshness,
        freshness_basis=(
            "product of per-item estimates: propagation seed "
            "space 2^31 (reachability estimate, not a lower "
            "bound), arithmetic operand space 90*90*3, glyph "
            "inventory, word pool"),
        permutation_count_P=1, audit_gain=None,
        audit_basis=(
            "not measured in construction (audit is expensive "
            "and invalid on semantic items); use "
            "measure_bundle_audit"),
        extra={
            "families": [item.family for item in items],
            "distinct_families": sorted({i.family for i in items}),
            "distinct_family_count":
                len({i.family for i in items}),
            "log10_freshness_N": math.log10(freshness),
            "all_unique_certified":
                all(i.task.unique for i in items),
            "generation_attempts": [i.attempts for i in items],
        })
    return Bundle(items=items, seed=seed, params=params)


def score_bundle(bundle: Bundle,
                 answers: Sequence[object]) -> BundleResult:
    """Score one answer per bundle item.

    Answers are Drawings, or plain-grid strings for semantic
    items, or canonical word-format strings for propagation
    items.  Reports mean, min, all-pass and fluctuation."""
    if len(answers) != bundle.k:
        raise ValueError(f"bundle has k={bundle.k} items, got "
                         f"{len(answers)} answers")
    verdicts: List[float] = []
    for item, answer in zip(bundle.items, answers):
        if isinstance(answer, Drawing):
            verdicts.append(
                verify_drawing(item.task, answer).verdict)
        elif item.semantic is not None:
            verdicts.append(item.semantic.verify_semantic_answer(
                str(answer)).write.verdict)
        else:
            verdicts.append(
                verify_answer(item.task, answer).verdict)
    stats = fluctuation_stats(verdicts)
    return BundleResult(
        verdicts=tuple(verdicts), mean=stats["mean"],
        minimum=stats["minimum"],
        all_pass=all(v == 1.0 for v in verdicts),
        stdev=stats["stdev"], variance=stats["variance"],
        score_range=stats["range"], k=bundle.k,
        families=bundle.families)


def measure_bundle_audit(bundle: Bundle) -> Dict[str, object]:
    """Audit the propagation items of a bundle (semantic items
    excluded: private rules).  Expensive -- small grids only.
    Returns per-item gains and mean/max over audited items."""
    gains: Dict[str, float] = {}
    for item in bundle.items:
        if item.family in PROPAGATION_FAMILIES:
            gains[item.task.task_id] = measure_audit_gain(
                item.task)["audit_gain"]  # type: ignore[assignment]
    vals = list(gains.values())
    return {
        "audited_items": len(vals),
        "excluded_semantic_items": bundle.k - len(vals),
        "gains": gains,
        "mean_gain": statistics.fmean(vals) if vals else None,
        "max_gain": max(vals) if vals else None,
    }


# ---------------------------------------------------------------------------
# 5. Priming-resistance variants
# ---------------------------------------------------------------------------

@dataclass
class PrimedTask:
    task: Task
    decoy: Drawing
    decoy_verdict: float
    decoy_cell_distance: int
    leak_issues: List[str]
    params: MechanismParams

    @property
    def prompt(self) -> str:
        return self.task.prompt


def _decoy_patterns(task: Task, rng: random.Random
                    ) -> List[Drawing]:
    """Misleading suggested patterns: checkerboard, solid
    inset rectangle, diagonal stripes -- in the task's first
    used colour/symbol, so they look plausible and are wrong."""
    color = task.ideal.colors_used()[0]
    symbol = task.ideal.symbols_used()[0]
    w, h = task.width, task.height
    patterns = []
    patterns.append(Drawing.from_cells(w, h, [
        Block(x=x, y=y, color=color, symbol=symbol)
        for y in range(h) for x in range(w) if (x + y) % 2 == 0]))
    patterns.append(Drawing.from_cells(w, h, [
        Block(x=x, y=y, color=color, symbol=symbol)
        for y in range(1, h - 1) for x in range(1, w - 1)]))
    patterns.append(Drawing.from_cells(w, h, [
        Block(x=x, y=y, color=color, symbol=symbol)
        for y in range(h) for x in range(w) if (x - y) % 3 == 0]))
    rng.shuffle(patterns)
    return patterns


def prime_task(task: Task, seed: int = 0,
               decoy: Optional[Drawing] = None) -> PrimedTask:
    """Priming-resistance variant of a public-rule task.

    The prompt gains a misleading suggested pattern that is
    measurably wrong (decoy verdict < 1.0, cell distance to
    the ideal reported).  Rules, ideal and uniqueness are
    unchanged, so scoring is unchanged by construction.
    Leak check: no non-empty ideal row appears in the primed
    prompt (the decoy must not accidentally quote the ideal).
    """
    if task.description.startswith("SEMANTIC"):
        raise ValueError(
            "prime_task is for public-rule tasks; use "
            "prime_semantic_task for semantic tasks")
    rng = random.Random(seed)
    candidates = [decoy] if decoy is not None else \
        _decoy_patterns(task, rng)
    ideal_rows = {row for row in task.ideal.rows_as_text()
                  if row.strip(".,")}
    for cand in candidates:
        if cand is None or cand == task.ideal:
            continue
        if (cand.width, cand.height) != (task.width, task.height):
            continue
        if ideal_rows & set(cand.rows_as_text()):
            continue
        decoy_verdict = verify_drawing(task, cand).verdict
        if decoy_verdict >= 1.0:
            continue
        distance = sum(
            1 for y in range(task.height) for x in range(task.width)
            if _cell_key(cand, x, y)
            != _cell_key(task.ideal, x, y))
        suggestion = (
            " Hint from a previous solver (it was confident): "
            "the pattern probably looks like this example, row "
            "by row: " + " / ".join(cand.rows_as_text()) + ".")
        primed = _copy_task(
            task, task_id=f"{task.task_id}-PRIMED{seed}",
            prompt=task.prompt + suggestion)
        primed.description = _describe(primed)
        leaks = [f"ideal row in primed prompt: {row}"
                 for row in ideal_rows if row in primed.prompt]
        if leaks:
            continue
        params = MechanismParams(
            mechanism="priming-resistance", breadth_k=1,
            freshness_space_N=None,
            freshness_basis=(
                "same task space as the original; priming adds "
                "no tasks, it adds a misleading surface"),
            permutation_count_P=1, audit_gain=None,
            audit_basis=(
                "baselines do not read the prompt, so audit gain "
                "is unchanged by construction; measured "
                "before/after in the report battery"),
            extra={"decoy_verdict": decoy_verdict,
                   "decoy_cell_distance": distance,
                   "decoy_filled": cand.n_filled,
                   "ideal_filled": task.ideal.n_filled})
        return PrimedTask(task=primed, decoy=cand,
                          decoy_verdict=decoy_verdict,
                          decoy_cell_distance=distance,
                          leak_issues=leaks, params=params)
    raise RuntimeError(
        "no decoy pattern was wrong, leak-free and distinct "
        "from the ideal")


@dataclass
class PrimedSemanticTask:
    semantic: SemanticTask
    wrong_answer: str
    wrong_answer_distance: int
    leak_issues: List[str]
    params: MechanismParams

    @property
    def prompt(self) -> str:
        return self.semantic.prompt


def prime_semantic_task(sem: SemanticTask,
                        wrong_answer: str) -> PrimedSemanticTask:
    """Semantic priming: the prompt suggests a WRONG answer.

    The ideal and scoring are unchanged; the correct answer
    still never appears in the prompt (leak-checked with the
    semantic leak audit).  The wrong answer's glyph distance
    to the ideal is measured and reported."""
    if wrong_answer == sem.answer_text:
        raise ValueError("priming suggestion must be wrong")
    suggestion = (f" Hint from a previous solver (it was "
                  f"confident): the answer is probably "
                  f"{wrong_answer!r}.")
    primed_task = _copy_task(
        sem.task, task_id=f"{sem.task.task_id}-PRIMED",
        prompt=sem.task.prompt + suggestion)
    primed = SemanticTask(
        task=primed_task, kind=sem.kind, question=sem.question,
        answer_text=sem.answer_text, candidates=sem.candidates,
        symbol=sem.symbol, dot_symbol=sem.dot_symbol,
        internal_symbol=sem.internal_symbol,
        internal_dot=sem.internal_dot, color=sem.color,
        scale=sem.scale, bbox=sem.bbox,
        public_count=sem.public_count)
    leaks = leak_check(primed)
    if leaks:
        raise RuntimeError(f"primed semantic task leaks: {leaks}")
    try:
        wrong_ideal = sem.candidate_ideal(wrong_answer)
        distance = sum(
            1 for y in range(sem.ideal.height)
            for x in range(sem.ideal.width)
            if _cell_key(wrong_ideal, x, y)
            != _cell_key(sem.ideal, x, y))
    except ValueError:
        distance = -1
    params = MechanismParams(
        mechanism="priming-resistance-semantic", breadth_k=1,
        freshness_space_N=len(sem.candidates),
        freshness_basis="decode-candidate count (lower bound)",
        permutation_count_P=1, audit_gain=None,
        audit_basis=_PRIVATE_AUDIT_REASON,
        extra={"wrong_answer": wrong_answer,
               "wrong_answer_cell_distance": distance})
    return PrimedSemanticTask(semantic=primed,
                              wrong_answer=wrong_answer,
                              wrong_answer_distance=distance,
                              leak_issues=leaks, params=params)


# ---------------------------------------------------------------------------
# 6. Self-verification subtask (checksum)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Checksum:
    total_filled: int
    row_counts: Tuple[int, ...]

    def to_dict(self) -> Dict[str, object]:
        return {"total_filled": self.total_filled,
                "row_counts": list(self.row_counts)}


@dataclass
class ChecksumResult:
    consistent: bool
    total_correct: bool
    row_match_fraction: float
    subscore: float
    claimed: Optional[Checksum]
    actual: Checksum
    issues: List[str]

    def to_dict(self) -> Dict[str, object]:
        return {
            "consistent": self.consistent,
            "total_correct": self.total_correct,
            "row_match_fraction": self.row_match_fraction,
            "subscore": self.subscore,
            "claimed": (self.claimed.to_dict()
                        if self.claimed else None),
            "actual": self.actual.to_dict(),
            "issues": list(self.issues),
        }


def checksum_of_drawing(drawing: Drawing) -> Checksum:
    """Filled-cell count + per-row filled counts."""
    rows = tuple(sum(1 for b in row if b is not None)
                 for row in drawing.cells)
    return Checksum(total_filled=sum(rows), row_counts=rows)


def format_checksum(checksum: Checksum) -> str:
    return (f"COUNT {checksum.total_filled}\n"
            f"ROWS {','.join(str(n) for n in checksum.row_counts)}")


def self_verification_instruction(height: int) -> str:
    return (f" After the drawing, add exactly two more lines: "
            f"'COUNT <total filled cells>' and 'ROWS "
            f"<filled cells in row 0>,...,<filled cells in row "
            f"{height - 1}>' ({height} numbers), counted from "
            f"your own drawing.")


def add_self_verification_to_prompt(prompt: str, height: int) -> str:
    return prompt + self_verification_instruction(height)


def parse_answer_with_checksum(
        text: str, height: int
) -> Tuple[List[str], Optional[Checksum], List[str]]:
    """Split an answer into drawing lines + claimed checksum.
    The last two non-empty lines must be COUNT / ROWS lines;
    anything else is a form issue, never silently accepted."""
    lines = [ln.rstrip() for ln in str(text).strip("\n").split("\n")]
    issues: List[str] = []
    if len(lines) < height + 2:
        return lines, None, [
            f"answer has {len(lines)} lines, expected "
            f"{height} drawing lines + COUNT + ROWS"]
    drawing_lines = lines[:height]
    count_line, rows_line = lines[height], lines[height + 1]
    if len(lines) > height + 2:
        issues.append(f"{len(lines) - height - 2} extra line(s) "
                      "after ROWS")
    claimed: Optional[Checksum] = None
    try:
        if not count_line.startswith("COUNT "):
            raise ValueError("missing COUNT line")
        total = int(count_line.split()[1])
        if not rows_line.startswith("ROWS "):
            raise ValueError("missing ROWS line")
        rows = tuple(int(v) for v in
                     rows_line.split(None, 1)[1].split(","))
        if len(rows) != height:
            issues.append(f"ROWS has {len(rows)} numbers, "
                          f"expected {height}")
        claimed = Checksum(total_filled=total, row_counts=rows)
    except (ValueError, IndexError) as exc:
        issues.append(f"checksum parse failed: {exc}")
    return drawing_lines, claimed, issues


def score_checksum(drawing: Drawing,
                   claimed: Optional[Checksum],
                   issues: Optional[List[str]] = None
                   ) -> ChecksumResult:
    """Consistency of the claimed checksum with the model's
    OWN drawing (separate subscore; the drawing verdict is
    scored elsewhere and unchanged).  Subscore: fraction of
    the height+1 numbers (total + rows) that match."""
    actual = checksum_of_drawing(drawing)
    issues = list(issues or [])
    if claimed is None:
        return ChecksumResult(
            consistent=False, total_correct=False,
            row_match_fraction=0.0, subscore=0.0, claimed=None,
            actual=actual, issues=issues or ["no checksum claimed"])
    height = drawing.height
    row_matches = sum(
        1 for i in range(min(height, len(claimed.row_counts)))
        if claimed.row_counts[i] == actual.row_counts[i])
    total_correct = claimed.total_filled == actual.total_filled
    consistent = (total_correct
                  and claimed.row_counts == actual.row_counts
                  and not issues)
    subscore = ((1 if total_correct else 0) + row_matches) / (
        height + 1)
    return ChecksumResult(
        consistent=consistent, total_correct=total_correct,
        row_match_fraction=row_matches / height if height else 0.0,
        subscore=subscore, claimed=claimed, actual=actual,
        issues=issues)


@dataclass
class SemanticChecksumResult:
    semantic: object          # SemanticResult
    checksum: ChecksumResult

    def to_dict(self) -> Dict[str, object]:
        return {"semantic": self.semantic.to_dict(),  # type: ignore[attr-defined]
                "checksum": self.checksum.to_dict()}


def verify_semantic_with_checksum(sem: SemanticTask,
                                  answer: str
                                  ) -> SemanticChecksumResult:
    """Semantic plain-grid answer + COUNT/ROWS checksum lines.
    The semantic verdict is exactly the semantic verdict on
    the drawing part; the checksum subscore is separate."""
    height = sem.task.height
    drawing_lines, claimed, issues = parse_answer_with_checksum(
        answer, height)
    semantic = sem.verify_semantic_answer("\n".join(drawing_lines))
    plain_to_internal, _ = _semantic_plain_maps(sem)
    drawing, _form = _parse_plain_grid(
        "\n".join(drawing_lines), sem.task.width, height,
        plain_to_internal, sem.color)
    checksum = score_checksum(drawing, claimed, issues)
    return SemanticChecksumResult(semantic=semantic,
                                  checksum=checksum)


def measure_single_cell_detection(
        drawing: Drawing,
        swap_symbol: Optional[str] = None) -> Dict[str, object]:
    """Exhaustive measured detection of single-cell errors by
    the filled-count checksum, when the claimed checksum is
    the ideal's: filled->empty and empty->filled flips change
    a row count (detected); symbol swaps keep every filled
    count (NOT detected -- the checksum's exact limit)."""
    claimed = checksum_of_drawing(drawing)
    color = drawing.colors_used()[0] if drawing.n_filled else "red"
    symbol = drawing.symbols_used()[0] if drawing.n_filled else "+"
    stats: Dict[str, List[int]] = {
        "filled_to_empty": [0, 0], "empty_to_filled": [0, 0],
        "symbol_swap": [0, 0]}
    for y in range(drawing.height):
        for x in range(drawing.width):
            cell = drawing.cells[y][x]
            variants: List[Tuple[str, Drawing]] = []
            if cell is not None:
                variants.append(("filled_to_empty",
                                 Drawing.from_cells(
                                     drawing.width, drawing.height,
                                     [b for b in
                                      drawing.filled_cells()
                                      if (b.x, b.y) != (x, y)])))
                if swap_symbol and swap_symbol != cell.symbol:
                    variants.append(("symbol_swap",
                                     Drawing.from_cells(
                                         drawing.width,
                                         drawing.height,
                                         [Block(x=b.x, y=b.y,
                                                color=b.color,
                                                symbol=(
                                                    swap_symbol
                                                    if (b.x, b.y)
                                                    == (x, y)
                                                    else b.symbol))
                                          for b in
                                          drawing.filled_cells()])))
            else:
                variants.append(("empty_to_filled",
                                 Drawing.from_cells(
                                     drawing.width, drawing.height,
                                     list(drawing.filled_cells())
                                     + [Block(x=x, y=y, color=color,
                                              symbol=symbol)])))
            for kind, variant in variants:
                stats[kind][1] += 1
                if not score_checksum(variant, claimed).consistent:
                    stats[kind][0] += 1
    return {
        kind: {"detected": d, "total": t,
               "rate": (d / t if t else None)}
        for kind, (d, t) in stats.items()}


# ---------------------------------------------------------------------------
# 7. Audit-driven selection
# ---------------------------------------------------------------------------

@dataclass
class AuditSelection:
    selected: Tuple[Task, ...]
    rejected: Tuple[Task, ...]
    gains: Tuple[Tuple[str, float, bool], ...]  # id, gain, solves
    threshold: float
    before_mean_gain: Optional[float]
    before_max_gain: Optional[float]
    after_mean_gain: Optional[float]
    after_max_gain: Optional[float]
    params: MechanismParams

    def to_dict(self) -> Dict[str, object]:
        return {
            "threshold": self.threshold,
            "selected": [t.task_id for t in self.selected],
            "rejected": [t.task_id for t in self.rejected],
            "gains": [{"task_id": i, "gain": g, "solves": s}
                      for i, g, s in self.gains],
            "before_mean_gain": self.before_mean_gain,
            "before_max_gain": self.before_max_gain,
            "after_mean_gain": self.after_mean_gain,
            "after_max_gain": self.after_max_gain,
        }


def select_by_audit(candidates: Sequence[Task],
                    threshold: float = 0.6,
                    require_not_solved: bool = True
                    ) -> AuditSelection:
    """Audit every candidate; select those with shortcut gain
    strictly below ``threshold`` (and, by default, not solved
    by any baseline).  Gains before/after selection are the
    measured audit gains -- selection lowers the measured
    gain of the issued set; it does not prove anything about
    strategies outside the nine named baselines."""
    if not candidates:
        raise ValueError("select_by_audit needs >= 1 candidate")
    gains: List[Tuple[str, float, bool]] = []
    selected: List[Task] = []
    rejected: List[Task] = []
    for task in candidates:
        audit = audit_task(task)
        gains.append((task.task_id, audit.shortcut_gain,
                      audit.shortcut_solves))
        keep = audit.shortcut_gain < threshold and (
            not require_not_solved or not audit.shortcut_solves)
        (selected if keep else rejected).append(task)
    before = [g for _i, g, _s in gains]
    after = [g for (i, g, _s) in gains
             if i in {t.task_id for t in selected}]
    params = MechanismParams(
        mechanism="audit-driven-selection",
        breadth_k=len(selected),
        freshness_space_N=len(candidates),
        freshness_basis=(
            "candidate battery size (measured); the underlying "
            "task space is the generator's, not this battery"),
        permutation_count_P=1,
        audit_gain=(statistics.fmean(after) if after else None),
        audit_basis=(
            f"measured mean gain of selected set; threshold "
            f"{threshold}; before mean "
            f"{statistics.fmean(before):.4f} max {max(before):.4f}"),
        extra={"candidates": len(candidates),
               "selected": len(selected),
               "selection_rate": len(selected) / len(candidates),
               "threshold": threshold})
    return AuditSelection(
        selected=tuple(selected), rejected=tuple(rejected),
        gains=tuple(gains), threshold=threshold,
        before_mean_gain=statistics.fmean(before),
        before_max_gain=max(before),
        after_mean_gain=(statistics.fmean(after) if after
                         else None),
        after_max_gain=(max(after) if after else None),
        params=params)


def generate_audit_candidates(
        seed: int = 0,
        families: Sequence[str] = ("symmetry", "tiling", "pyramid"),
        size: int = 5, per_family: int = 2) -> List[Task]:
    """Candidate battery for audit selection.  Default size 5:
    the audit's measured cost explodes above that (module
    docstring), so larger sizes are the caller's explicit
    choice, with the cost on them."""
    rng = random.Random(seed)
    out: List[Task] = []
    for family in families:
        made = 0
        attempts = 0
        while made < per_family and attempts < 20:
            attempts += 1
            task = generate_propagation_task(
                seed=rng.randrange(2 ** 31), width=size,
                height=size, family=family)
            if task is not None:
                out.append(task)
                made += 1
        if made < per_family:
            raise RuntimeError(
                f"family {family!r} produced {made}/"
                f"{per_family} candidates at {size}x{size}")
    return out


def audit_selected_battery(seed: int = 0, threshold: float = 0.6,
                           families: Sequence[str] = (
                               "symmetry", "tiling", "pyramid"),
                           size: int = 5, per_family: int = 2
                           ) -> AuditSelection:
    """Generate a seed battery and audit-select from it."""
    candidates = generate_audit_candidates(
        seed=seed, families=families, size=size,
        per_family=per_family)
    return select_by_audit(candidates, threshold=threshold)


def estimate_freshness_battery(family: str, seeds: Sequence[int],
                               width: int = 9, height: int = 9
                               ) -> Dict[str, object]:
    """Measured freshness lower bound for one propagation
    family: generate one task per seed and count DISTINCT
    ideals.  Distinct observed tasks are a proven lower bound
    on the family's task space at this size; collisions and
    generation failures are reported, not hidden."""
    ideals = set()
    failures = 0
    for seed in seeds:
        task = generate_propagation_task(
            seed=int(seed), width=width, height=height,
            family=family)
        if task is None:
            failures += 1
            continue
        ideals.add(task.ideal.rows_as_text())
    return {
        "family": family, "size": [width, height],
        "seeds_tried": len(seeds), "failures": failures,
        "distinct_ideals": len(ideals),
        "freshness_lower_bound_N": len(ideals),
        "basis": "observed distinct ideals (lower bound)",
    }
