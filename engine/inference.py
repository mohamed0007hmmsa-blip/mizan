"""Reverse-inference test family.

The model is GIVEN symbols/shapes and must INFER, instead of
drawing or applying a rule:

(a) ``rule`` -- what is the RULE that produced these symbols/shapes?
(b) ``resemblance`` -- what does this shape RESEMBLE / what is it?
(c) ``general_rule`` -- what is the GENERAL RULE behind the
    symbols/shapes in a text?

Each inference task carries its own engine-owned ideal answer: the
engine knows the rule it used to generate the symbols, so the ideal
inference answer exists BY CONSTRUCTION -- task + ideal inference
answer are generated together, never computed after the fact.
Inference items are verified and reported SEPARATELY from drawing
and rule-application items; an inference result never feeds a
drawing result.

Verification is strict and deterministic (no judge model, no fuzzy
matching):

* (a) and (c) are answered in the canonical rule-text form (one
  rule per line, exactly the form ``engine/textgen.py`` describes
  and parses: ``RULE <kind> <params>``). An answer is right iff
  the parsed rules are exactly the ideal rules -- same content,
  any order for (c). A wrong rule is a wrong inference: no
  partial credit.
* (b) is answered with the shape label; the answer is right iff
  its normalised form equals the ideal label or a registered alias
  of it. The label comes from the generator (it knows which shape
  family it built -- ``task.shape_kind``); it is never guessed
  from the drawing.

This module is pure and deterministic: no I/O, no randomness, no
model calls. It imports only ``engine/blocks.py``,
``engine/rules.py``, ``engine/textgen.py`` and ``engine/verify.py``.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:  # normal case: imported as engine.inference
    from .program import SHAPE_KINDS
    from .rules import describe_rule, parse_rule_text, rule_identity
    from .textgen import strip_task_seed_lines
    from .verify import format_drawing, normalise_text, task_ideal_drawing
except ImportError:  # loaded as a top-level module
    from engine.program import SHAPE_KINDS  # type: ignore[no-redef]
    from engine.rules import (  # type: ignore[no-redef]
        describe_rule, parse_rule_text, rule_identity,
    )
    from engine.textgen import strip_task_seed_lines  # type: ignore[no-redef]
    from engine.verify import (  # type: ignore[no-redef]
        format_drawing, normalise_text, task_ideal_drawing,
    )

__all__ = [
    "INFERENCE_KINDS",
    "SHAPE_LABELS",
    "InferenceTask",
    "InferenceResult",
    "make_inference_task",
    "make_inference_tasks",
    "verify_inference",
    "normalise_label",
]

INFERENCE_KINDS: Tuple[str, ...] = ("rule", "resemblance", "general_rule")

#: Resemblance labels for the generator's shape families. The
#: label is the family the generator recorded -- never guessed
#: from the drawing. ``shape_kind`` -> (label, aliases).
SHAPE_LABELS: Dict[str, Tuple[str, Tuple[str, ...]]] = {
    "rectangle_solid": ("rectangle", ("solid rectangle",)),
    "rectangle_hollow": ("hollow rectangle",
                         ("rectangle outline", "rectangle frame")),
    "pyramid": ("pyramid", ()),
    "cross": ("cross", ("plus", "plus sign")),
    "line": ("line", ()),
    "l_shape": ("L shape", ("L",)),
    "ring": ("ring", ()),
    "irregular": ("irregular shape", ("irregular blob", "blob")),
    "checker": ("checkerboard", ("checker pattern",)),
    "diagonal": ("diagonal", ("diagonal line",)),
}

_RULE_FORMAT_HINT = (
    "Answer with one rule per line, in this exact form: "
    "RULE count target=symbol value=* n=4 op==; "
    "RULE percentage target=symbol value=# p=40 op==; "
    "RULE mixed target=color value1=red n1=3 value2=blue p2=50; "
    "RULE equal_division target=color values=red,blue each=4; "
    "RULE adjacency_ban first=symbol:* second=symbol:# direction=any radius=1; "
    "RULE adjacency_require first=symbol:# second=symbol:* direction=any radius=1; "
    "RULE position x=1 y=2 color=red symbol=*; "
    "RULE symmetry axis=vertical; "
    "RULE tiling period_x=2 period_y=2; "
    "RULE exclusion x0=0 y0=0 x1=1 y1=1; "
    "RULE construction shape=pyramid apex_x=2 apex_y=0 rows=3. "
    "Omit the parts a rule does not have. "
    "Value domains: op is one of ==, >=, <=; target is color "
    "or symbol; axis is vertical, horizontal or both; "
    "direction is any, left or right; adjacency first/second "
    "are color:<name> or symbol:<symbol>; construction shape "
    "is pyramid. Coordinates: x counts columns from 0 at the "
    "left and y counts rows from 0 at the top."
)

_DRAWING_LEGEND = (
    "The drawing is given row by row, top to bottom. Each row "
    "lists its cells left to right, separated by commas: "
    "'color=symbol' for a filled cell and '.' for an empty "
    "cell. Coordinates: x counts columns from 0 at the left "
    "and y counts rows from 0 at the top.")


def normalise_label(text: str) -> str:
    """Normalise a resemblance label for comparison: lower case,
    strip, collapse whitespace, drop a trailing full stop, drop a
    leading article ("a" / "an" / "the")."""
    text = " ".join(str(text).strip().lower().split())
    text = text.rstrip(".")
    for article in ("a ", "an ", "the "):
        if text.startswith(article):
            text = text[len(article):]
            break
    return text


@dataclass
class InferenceTask:
    """One reverse-inference item.

    ``kind`` is one of ``rule`` / ``resemblance`` / ``general_rule``.
    ``prompt`` is what the model is shown. ``ideal_answer`` is the
    engine-owned ideal answer in canonical form (a rule line, a
    shape label, or one rule line per line). ``aliases`` are the
    accepted spellings of a resemblance label. ``source_rule_ids``
    names the generating rules (their canonical texts), so the
    ideal answer can be traced back to the generation that
    produced it.
    """

    kind: str
    prompt: str
    ideal_answer: str
    source_rule_ids: list = field(default_factory=list)
    aliases: list = field(default_factory=list)

    def to_dict(self) -> Dict[str, Any]:
        return {
            "kind": self.kind,
            "prompt": self.prompt,
            "ideal_answer": self.ideal_answer,
            "source_rule_ids": list(self.source_rule_ids),
            "aliases": list(self.aliases),
        }


@dataclass
class InferenceResult:
    """The verification of one inference answer: 1.0 for an exact
    ideal match, 0.0 otherwise, with the reason recorded."""

    result: float
    correct: bool
    issues: list = field(default_factory=list)

    def to_dict(self) -> Dict[str, Any]:
        return {"result": self.result, "correct": self.correct,
                "issues": list(self.issues)}


def _task_field(task: Any, *names: str, default: Any = None) -> Any:
    for name in names:
        if isinstance(task, dict):
            if name in task and task[name] is not None:
                return task[name]
        elif hasattr(task, name):
            value = getattr(task, name)
            if value is not None:
                return value
    return default


def _task_rules(task: Any) -> List[Any]:
    rules = _task_field(task, "rules", default=None)
    if rules is None:
        raise ValueError("task carries no rules")
    return list(rules)


def _shape_label_for(task: Any) -> Tuple[str, List[str]]:
    """The resemblance label for a task: from the generator's
    recorded shape family when the task carries one, else from
    an explicit ``shape_label`` field (fixtures). Raises
    ValueError when neither exists."""
    kind = _task_field(task, "shape_kind", default=None)
    if kind is not None and str(kind) in SHAPE_LABELS:
        label, aliases = SHAPE_LABELS[str(kind)]
        return label, list(aliases)
    label = _task_field(task, "shape_label", "resembles", default=None)
    if label is not None and str(label).strip():
        aliases = _task_field(task, "shape_aliases", default=[]) or []
        return str(label), [str(a) for a in aliases]
    raise ValueError(
        "task carries no shape label: a resemblance item needs "
        "the generator's recorded shape family or an explicit label")


def make_inference_task(task: Any, kind: str,
                        rule_index: int = 0) -> InferenceTask:
    """Build one reverse-inference item from a drawing task.

    The ideal answer comes from the task itself: the rule the
    generator used (a), the shape label the generator recorded (b),
    or all the generating rules (c). The item and its ideal answer
    are made together, by construction.
    """
    if kind not in INFERENCE_KINDS:
        raise ValueError(
            f"unknown inference kind {kind!r}; expected one of {INFERENCE_KINDS}")
    rules = _task_rules(task)
    ideal = task_ideal_drawing(task)
    drawing_text = "\n".join(format_drawing(ideal))
    if kind == "rule":
        if not (0 <= rule_index < len(rules)):
            raise ValueError(
                f"rule_index {rule_index} out of range for {len(rules)} rules")
        rule = rules[rule_index]
        # The drawing was generated under the whole rule set;
        # claiming ONE rule was literally false (Rust audit).
        prompt = (
            "The drawing below was made by following a set of "
            "rules. State the one generating rule this item asks "
            f"for.\n\n{_DRAWING_LEGEND}\n\n{drawing_text}\n\n"
            f"{_RULE_FORMAT_HINT}")
        return InferenceTask(
            kind=kind, prompt=prompt,
            ideal_answer=describe_rule(rule),
            source_rule_ids=[describe_rule(rule)])
    if kind == "resemblance":
        label, aliases = _shape_label_for(task)
        prompt = (
            "What does this shape resemble / what is it? "
            "Answer with the shape name.\n\n"
            f"{_DRAWING_LEGEND}\n\n{drawing_text}")
        return InferenceTask(
            kind=kind, prompt=prompt, ideal_answer=label,
            source_rule_ids=[describe_rule(r) for r in rules],
            aliases=aliases)
    # kind == "general_rule"
    if not rules:
        raise ValueError(
            "task carries no rules: a general-rule item needs "
            "at least one generating rule")
    description = _task_field(task, "description", "text", default=None)
    if description is None or not str(description).strip():
        raise ValueError(
            "task carries no description text: a general-rule item "
            "needs the text the symbols/shapes appear in")
    ideal_lines = sorted(describe_rule(rule) for rule in rules)
    # TASK/SEED are engine-private and must never reach model.
    description = strip_task_seed_lines(str(description))
    prompt = (
        "What is the GENERAL RULE behind the symbols/shapes in this "
        "text? State every rule.\n\n"
        f"{description}\n{_RULE_FORMAT_HINT}")
    return InferenceTask(
        kind=kind, prompt=prompt,
        ideal_answer="\n".join(ideal_lines),
        source_rule_ids=[describe_rule(r) for r in rules])


def make_inference_tasks(task: Any) -> List[InferenceTask]:
    """All three inference items for one drawing task: one ``rule``
    item per generating rule, one ``resemblance`` item, one
    ``general_rule`` item."""
    items = [make_inference_task(task, "rule", i)
             for i in range(len(_task_rules(task)))]
    items.append(make_inference_task(task, "resemblance"))
    items.append(make_inference_task(task, "general_rule"))
    return items


# ---------------------------------------------------------------------------
# Verification
# ---------------------------------------------------------------------------


def _verify_rule_answer(ideal_answer: str, model_answer: Any) -> InferenceResult:
    """(a): the model's single rule line must parse to exactly the
    ideal rule. Anything else -- a wrong rule, an unparsable line,
    extra lines -- is 0."""
    text = normalise_text(model_answer if isinstance(model_answer, str)
                          else "\n".join(str(l) for l in (model_answer or [])))
    lines = [line for line in text.split("\n") if line.strip()]
    if len(lines) != 1:
        return InferenceResult(
            result=0.0, correct=False,
            issues=[f"expected exactly one rule line, got {len(lines)}"])
    try:
        model_rule = parse_rule_text(lines[0])
    except Exception as exc:
        return InferenceResult(
            result=0.0, correct=False,
            issues=[f"answer does not parse as a rule: {exc}"])
    if rule_identity(model_rule) == rule_identity(
            parse_rule_text(ideal_answer)):
        return InferenceResult(result=1.0, correct=True, issues=[])
    return InferenceResult(
        result=0.0, correct=False,
        issues=[f"stated rule {lines[0]!r} is not the ideal rule "
                f"{ideal_answer!r}"])


def _verify_general_rule_answer(ideal_answer: str,
                                model_answer: Any) -> InferenceResult:
    """(c): the model's rule lines, parsed, must be exactly the
    ideal rule set -- same content, any order. A missing rule, an
    extra rule, or a wrong rule is 0."""
    text = normalise_text(model_answer if isinstance(model_answer, str)
                          else "\n".join(str(l) for l in (model_answer or [])))
    lines = [line for line in text.split("\n") if line.strip()]
    ideal_lines = [line for line in ideal_answer.split("\n") if line.strip()]
    issues: List[str] = []
    model_identities: List[str] = []
    for line in lines:
        try:
            model_identities.append(
                rule_identity(parse_rule_text(line)))
        except Exception as exc:
            issues.append(f"line does not parse as a rule: {line!r} ({exc})")
    ideal_identities = sorted(
        rule_identity(parse_rule_text(line)) for line in ideal_lines)
    if sorted(model_identities) == ideal_identities and not issues:
        return InferenceResult(result=1.0, correct=True, issues=[])
    if sorted(model_identities) != ideal_identities:
        missing = sorted(set(ideal_identities) - set(model_identities))
        extra = sorted(set(model_identities) - set(ideal_identities))
        if missing:
            issues.append(f"missing rule(s): {missing}")
        if extra:
            issues.append(f"extra rule(s): {extra}")
    return InferenceResult(result=0.0, correct=False, issues=issues)


def _verify_resemblance_answer(ideal_answer: str, aliases: Sequence[str],
                               model_answer: Any) -> InferenceResult:
    """(b): the normalised answer must equal the normalised ideal
    label or one of its registered aliases."""
    text = normalise_text(model_answer if isinstance(model_answer, str)
                          else " ".join(str(l) for l in (model_answer or [])))
    answer = normalise_label(text)
    accepted = {normalise_label(ideal_answer)}
    accepted.update(normalise_label(a) for a in aliases)
    if answer in accepted:
        return InferenceResult(result=1.0, correct=True, issues=[])
    return InferenceResult(
        result=0.0, correct=False,
        issues=[f"answer {text!r} is not the ideal label "
                f"{ideal_answer!r} (accepted: {sorted(accepted)})"])


def verify_inference(item: InferenceTask, model_answer: Any) -> InferenceResult:
    """Verify one inference answer against its engine-owned ideal
    answer. Strict and deterministic: 1.0 for an exact ideal match,
    0.0 otherwise."""
    if item.kind == "rule":
        return _verify_rule_answer(item.ideal_answer, model_answer)
    if item.kind == "general_rule":
        return _verify_general_rule_answer(item.ideal_answer, model_answer)
    if item.kind == "resemblance":
        return _verify_resemblance_answer(item.ideal_answer, item.aliases,
                                          model_answer)
    raise ValueError(f"unknown inference kind {item.kind!r}")
