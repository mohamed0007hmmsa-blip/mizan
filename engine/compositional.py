"""Compositional semantic generator (Mohamed refinement, 2026-12-18).

Semantic tasks must NOT be letters alone: words and full texts
intertwined/connected, verified together as ONE composition, not
each alone; sometimes a single letter, sometimes a word / text /
multi-part composition per the engine's random request; diversity
huge/infinite because seeds are infinite.

A compositional task is ONE grid holding several parts mixed
together -- single letter (Latin/Arabic), word, number, arithmetic
question fragment (its computed answer is drawn, never stated),
short multi-word text fragment, symbol motif -- placed with spatial
relations (above / below / left / right / inside a frame /
interleaved rows / shared border / overlapping bounding boxes with
non-colliding ink).  The prompt states the WHOLE composition
request: every part, its relation, its exact bounding box, its
symbol, the grid, and the total filled count.  It never states the
answer to a computed part (leak-checked).

JOINT VERIFICATION, exact: the ideal is the whole composition.
The headline verdict is joint -- one part wrong means verdict 0,
however perfect the other parts are.  Per-part diagnostics (which
part is wrong, its cell errors) are reported ALONGSIDE, never as
separate task scores.  Uniqueness: engine-private constraints
(exclusion cover of every empty cell + exact counts + position
pinning of every non-majority symbol) pin the whole grid cell for
cell, certified per task by ``propagate.prove_unique``;
``unique=True`` only when that certification ran and passed.  The
public conditions (relations + bounding boxes + counts) are the
specification the model executes; the private rules are never
shown (they would spell out the answer), same documented departure
as ``engine.semantic``.

AXES COVERED HERE (Mohamed generalization, 2026-12-18): languages
Arabic / English / German (German in plain Latin glyphs -- no
umlaut glyphs in the canonical table), mixed Arabic+Latin+number
parts in one composition, symbol alphabets (per-part symbol from a
configurable alphabet, body/dot symbol pairs), scales (per-part
integer scale, randomly 1 or 2 for short parts), and meeting /
adjacency relations (beside / touching / between / shared border /
interleaved / overlapping bounding boxes / inside frame).  The
full orthogonal-axes system is engine/axes.py (separate worker);
this module covers the axes above inside the compositional
generator only.

INFINITE VARIETY, exact scope: the seed space is unbounded and the
task space is proven infinite in ``lean/Infinitude.lean`` (an
injective Nat -> Task family, plus a 2^B counting bound).  The
stronger claim "distinct seeds always give distinct tasks" is
FALSE for this generator in fixed-parameter corners (e.g.
n_parts=1, kinds=["letter"] has finitely many outcomes, so seeds
collide by pigeonhole -- witnessed in the tests and refuted in
Lean for the abstract corner).  In the full random space,
distinctness is measured empirically (``measure_distinctness``),
not asserted.
"""

from __future__ import annotations

import hashlib
import random
import re
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from .blocks import Block, Drawing, is_valid_token
from .program import Rule, Task, rule_params
from .propagate import prove_unique
from .semantic import (ARABIC_GLYPHS, GLYPHS, _spell_number,
                       compose_text, glyph_rows)
from .verify import WriteResult, verify_drawing

__all__ = [
    "KINDS", "RELATIONS", "MOTIFS", "WORDS", "TEXTS", "LANGUAGES",
    "WORDS_BY_LANGUAGE", "TEXTS_BY_LANGUAGE",
    "PartSpec", "PlacedPart", "PartDiagnostic",
    "CompositionalTask", "CompositionalResult",
    "generate_compositional_task", "generate_compositional_custom",
    "leak_check_compositional", "measure_distinctness",
    "parameter_space_estimate",
]

KINDS = ("letter", "word", "number", "arithmetic", "text", "motif")
RELATIONS = ("above", "below", "left", "right", "beside",
             "touching", "between", "inside_frame",
             "interleaved", "shared_border", "overlap_bbox",
             "connected")
LANGUAGES = ("en", "de", "ar")
MOTIFS = ("frame", "diamond", "cross", "checker", "triangle",
          "stripes")

#: Latin words (uppercase glyphs only) and Arabic words built only
#: from the canonical Arabic glyph table in engine.semantic.
WORDS_EN = (
    "HELLO", "WORLD", "ENGINE", "SYMBOL", "PATTERN", "LOGIC",
    "MIND", "STAR", "MOON", "RIVER", "LIGHT", "STONE", "OCEAN",
    "BRIDGE", "GARDEN", "SIGNAL", "MIRROR", "SPIRAL", "VECTOR",
)
#: German words in plain Latin glyphs (no umlaut glyphs in the
#: canonical table, so words needing them are not used).
WORDS_DE = (
    "WASSER", "SONNE", "MOND", "STERN", "LICHT", "HAUS", "BAUM",
    "WEG", "ZEIT", "WORT", "BILD", "RAUM", "ZAHL", "WELT",
    "GEIST", "FORM", "LINIE", "KREIS",
)
WORDS_AR = (
    "سلام", "كتاب", "نور", "شمس", "قمر", "باب", "دار", "علم",
    "كلام", "يوسف", "محمد", "حلم", "بحر", "ليل",
)
WORDS = WORDS_EN + WORDS_DE + WORDS_AR
WORDS_BY_LANGUAGE = {"en": WORDS_EN, "de": WORDS_DE, "ar": WORDS_AR}
TEXTS_EN = (
    "HELLO WORLD", "MIND AND LOGIC", "DRAW THE STAR",
    "SYMBOL AND PATTERN", "LIGHT OVER RIVER", "THE ENGINE THINKS",
)
TEXTS_DE = (
    "SONNE UND MOND", "WORT UND BILD", "LICHT UND ZEIT",
    "DER WEG IST LANG",
)
TEXTS_AR = ("سلام نور", "كتاب علم", "شمس قمر", "نور بحر")
TEXTS = TEXTS_EN + TEXTS_DE + TEXTS_AR
TEXTS_BY_LANGUAGE = {"en": TEXTS_EN, "de": TEXTS_DE, "ar": TEXTS_AR}
LANGUAGE_NAMES = {"en": "English", "de": "German", "ar": "Arabic"}
LATIN_LETTERS = tuple("ABCDEFGHIJKLMNOPQRSTUVWXYZ")
#: Plain-grid symbols a part may be drawn with.  '=' and ',' etc.
#: are canonical-text delimiters internally; '=' maps to 'eq'.
SYMBOL_PALETTE = ("#", "+", "*", "@", "%", "=", "~", "/", "o", "-")
_PLAIN_ALIASES = {"=": "eq", ",": "comma", ":": "colon",
                  ";": "semi", "|": "pipe"}


def _internal_token(plain: str) -> str:
    if is_valid_token(plain):
        return plain
    if plain in _PLAIN_ALIASES:
        return _PLAIN_ALIASES[plain]
    raise ValueError(f"symbol {plain!r} cannot be an engine token")


def _validate_symbol(symbol: object, what: str = "symbol") -> str:
    if not isinstance(symbol, str) or len(symbol) != 1 \
            or symbol == "." or symbol.isspace():
        raise ValueError(
            f"{what} must be one non-'.' character, got {symbol!r}")
    _internal_token(symbol)
    return symbol


# ---------------------------------------------------------------------------
# Part specification / placement
# ---------------------------------------------------------------------------

@dataclass
class PartSpec:
    """One requested part.  ``text`` is the text to draw for
    letter/word/number/text parts; for arithmetic, ``a``/``b``/``op``
    state the question and the ANSWER is drawn (never in the
    prompt); for motif, ``motif`` + ``width``/``height``.
    ``relation`` is this part's relation to ``anchor`` (default:
    the previous part; the first part has no anchor unless its
    relation is ``inside_frame``)."""
    kind: str
    text: Optional[str] = None
    a: Optional[int] = None
    b: Optional[int] = None
    op: str = "+"
    motif: Optional[str] = None
    width: Optional[int] = None
    height: Optional[int] = None
    relation: Optional[str] = None
    anchor: Optional[int] = None
    anchor2: Optional[int] = None   # second anchor, for "between"
    language: Optional[str] = None  # "en" | "de" | "ar"
    symbol: str = "#"
    dot_symbol: Optional[str] = None
    scale: int = 1

    @classmethod
    def from_dict(cls, spec: Dict[str, object]) -> "PartSpec":
        allowed = {f for f in cls.__dataclass_fields__} | {"value"}
        unknown = set(spec) - allowed
        if unknown:
            raise ValueError(f"unknown part fields: {sorted(unknown)}")
        spec = dict(spec)
        if "value" in spec:
            if spec.get("text") is not None:
                raise ValueError("part has both 'value' and 'text'")
            spec["text"] = str(spec.pop("value"))
        return cls(**spec)  # type: ignore[arg-type]


@dataclass
class PlacedPart:
    """A part placed in the composition grid (engine-private
    answer text included; the prompt never states computed
    answers)."""
    index: int
    kind: str
    request: str                 # prompt sentence for this part
    answer_text: Optional[str]   # text drawn (None for motif)
    relation: Optional[str]
    anchor: Optional[int]
    symbol: str                  # plain-grid character
    dot_symbol: Optional[str]
    internal_symbol: str
    internal_dot: Optional[str]
    bbox: Tuple[int, int, int, int]        # x0,y0,x1,y1 inclusive
    inner_bbox: Optional[Tuple[int, int, int, int]]  # inside_frame
    anchor2: Optional[int] = None
    language: Optional[str] = None
    ink: Dict[Tuple[int, int], str] = field(default_factory=dict)
    # ink maps (x,y) -> internal symbol token


@dataclass
class PartDiagnostic:
    """Per-part diagnostic ONLY -- never a separate task score.
    The headline verdict is the joint verdict on the whole grid."""
    index: int
    kind: str
    correct: bool
    ink_matching: int
    ink_total: int
    cells_matching: int
    cells_total: int
    error_cells: int

    @property
    def error_rate(self) -> float:
        return self.error_cells / self.cells_total \
            if self.cells_total else 0.0

    def to_dict(self) -> Dict[str, object]:
        return {"index": self.index, "kind": self.kind,
                "correct": self.correct,
                "ink_matching": self.ink_matching,
                "ink_total": self.ink_total,
                "cells_matching": self.cells_matching,
                "cells_total": self.cells_total,
                "error_cells": self.error_cells,
                "error_rate": self.error_rate}


@dataclass
class CompositionalResult:
    """Joint result: headline verdict on the WHOLE composition,
    plus per-part diagnostics localising which part is wrong."""
    write: WriteResult
    per_part: Tuple[PartDiagnostic, ...]
    form_issues: List[str] = field(default_factory=list)

    @property
    def verdict(self) -> float:
        return self.write.verdict

    @property
    def content_score(self) -> float:
        return self.write.content_score

    @property
    def form_score(self) -> float:
        return self.write.form_score

    @property
    def error_rate(self) -> float:
        return self.write.content_error_rate

    @property
    def wrong_parts(self) -> Tuple[int, ...]:
        return tuple(d.index for d in self.per_part if not d.correct)

    def to_dict(self) -> Dict[str, object]:
        return {"verdict": self.verdict,
                "content_score": self.content_score,
                "form_score": self.form_score,
                "error_rate": self.error_rate,
                "wrong_parts": list(self.wrong_parts),
                "per_part": [d.to_dict() for d in self.per_part],
                "form_issues": list(self.form_issues),
                "write": self.write.to_dict()}


# ---------------------------------------------------------------------------
# Part ink construction (witness-first: ink built, then placed)
# ---------------------------------------------------------------------------

def _motif_ink(motif: str, w: int, h: int) -> Dict[Tuple[int, int], str]:
    """Motif ink in local coordinates, '#' = ink.  Deterministic
    canonical patterns; frame is the hollow rectangle border."""
    if motif not in MOTIFS:
        raise ValueError(f"unknown motif {motif!r} (use {MOTIFS})")
    if w < 3 or h < 3:
        raise ValueError(f"motif needs width,height >= 3, got {w}x{h}")
    ink: Dict[Tuple[int, int], str] = {}
    for y in range(h):
        for x in range(w):
            on = False
            if motif == "frame":
                on = x in (0, w - 1) or y in (0, h - 1)
            elif motif == "diamond":
                cx, cy = (w - 1) / 2, (h - 1) / 2
                on = abs(abs(x - cx) / max(cx, 1)
                         + abs(y - cy) / max(cy, 1) - 1) < 0.34
            elif motif == "cross":
                on = x == w // 2 or y == h // 2
            elif motif == "checker":
                on = (x + y) % 2 == 0
            elif motif == "triangle":
                on = y == h - 1 or x == (w - 1) * y // max(h - 1, 1) \
                    or x == (w - 1) - (w - 1) * y // max(h - 1, 1)
            elif motif == "stripes":
                on = y % 2 == 0
            if on:
                ink[(x, y)] = "#"
    if not ink:
        raise ValueError(f"motif {motif!r} at {w}x{h} has no ink")
    return ink


def _part_local_ink(spec: PartSpec) -> Tuple[Dict[Tuple[int, int], str],
                                             int, int, Optional[str],
                                             str]:
    """Validate a spec; return (local ink by ink-class, w, h,
    answer_text, request sentence without placement)."""
    if spec.kind not in KINDS:
        raise ValueError(f"unknown kind {spec.kind!r} (use {KINDS})")
    if spec.scale < 1 or not isinstance(spec.scale, int):
        raise ValueError(f"scale must be an integer >= 1, got {spec.scale!r}")
    if spec.language is not None and spec.language not in LANGUAGES:
        raise ValueError(f"unknown language {spec.language!r} "
                         f"(use {LANGUAGES})")
    _validate_symbol(spec.symbol)
    if spec.dot_symbol is not None:
        _validate_symbol(spec.dot_symbol, "dot_symbol")
        if spec.dot_symbol == spec.symbol:
            raise ValueError("dot_symbol must differ from symbol")
    if spec.kind == "motif":
        if spec.text is not None or spec.a is not None:
            raise ValueError("motif part takes motif/width/height, "
                             "not text/arithmetic fields")
        motif = spec.motif or "frame"
        w = spec.width if spec.width is not None else 15
        h = spec.height if spec.height is not None else 9
        ink = _motif_ink(motif, w, h)
        return ink, w, h, None, f"draw a {motif} motif"
    if spec.kind == "arithmetic":
        if spec.text is not None:
            raise ValueError("arithmetic part takes a/b/op, not text "
                             "(the answer is computed, not given)")
        if spec.a is None or spec.b is None:
            raise ValueError("arithmetic part needs both a and b")
        ops = {"+": spec.a + spec.b, "-": spec.a - spec.b,
               "*": spec.a * spec.b}
        if spec.op not in ops:
            raise ValueError(f"unsupported op {spec.op!r} (use +, -, *)")
        result = ops[spec.op]
        if result < 0:
            raise ValueError("negative arithmetic result is "
                             "unsupported; choose other operands")
        answer = str(result)
        cells, cw, ch = compose_text(answer, scale=spec.scale)
        return cells, cw, ch, answer, \
            f"compute {spec.a} {spec.op} {spec.b} and draw the result"
    # letter / word / number / text: text is the request.
    text = spec.text
    if text is None or text == "":
        raise ValueError(f"{spec.kind} part needs non-empty text")
    if spec.kind == "letter" and len(text) != 1:
        raise ValueError(f"letter part needs exactly one character, "
                         f"got {text!r}")
    if spec.kind == "word" and (" " in text or len(text) < 2):
        raise ValueError(f"word part needs one word of length >= 2, "
                         f"got {text!r}")
    if spec.kind == "text" and " " not in text.strip():
        raise ValueError(f"text part needs a multi-word fragment, "
                         f"got {text!r}")
    if spec.kind == "number" and not text.isdigit():
        raise ValueError(f"number part needs digits only, got {text!r}")
    for ch in text:
        glyph_rows(ch)  # raises KeyError: no canonical glyph
    if spec.language == "ar" and not any(c in ARABIC_GLYPHS
                                         for c in text):
        raise ValueError(f"language='ar' but text {text!r} has no "
                         f"Arabic glyph")
    if spec.language in ("en", "de") and any(c in ARABIC_GLYPHS
                                             for c in text):
        raise ValueError(f"language={spec.language!r} but text "
                         f"{text!r} contains Arabic glyphs")
    cells, cw, chh = compose_text(text, scale=spec.scale)
    lang = LANGUAGE_NAMES.get(spec.language or "", "")
    lang = (lang + " ") if lang else ""
    if spec.kind == "letter":
        script = "Arabic" if text in ARABIC_GLYPHS else "Latin"
        req = f"draw the {lang or script + ' '}letter {text!r}"
        if text in ARABIC_GLYPHS:
            req += " in its isolated form"
    elif spec.kind == "number":
        req = f"draw the number {text}"
    elif spec.kind == "word":
        req = f"draw the {lang}word {text!r} as glyphs"
    else:
        req = f"draw the {lang}text {text!r} as glyphs"
    return cells, cw, chh, text, req


# ---------------------------------------------------------------------------
# Layout: place parts one by one under their relations.
# Coordinates may go negative mid-layout (above/left of an anchor);
# everything is shifted into the positive quadrant at the end.
# Ink collision between parts is always rejected.
# ---------------------------------------------------------------------------

@dataclass
class _Placed:
    spec: PartSpec
    ink: Dict[Tuple[int, int], str]   # absolute, ink-class values
    bbox: Tuple[int, int, int, int]
    inner_bbox: Optional[Tuple[int, int, int, int]]
    answer_text: Optional[str]
    request: str
    frame_ink: Dict[Tuple[int, int], str] = field(default_factory=dict)


def _shift(placed: List[_Placed], dx: int, dy: int) -> None:
    for p in placed:
        p.ink = {(x + dx, y + dy): v for (x, y), v in p.ink.items()}
        p.frame_ink = {(x + dx, y + dy): v
                       for (x, y), v in p.frame_ink.items()}
        x0, y0, x1, y1 = p.bbox
        p.bbox = (x0 + dx, y0 + dy, x1 + dx, y1 + dy)
        if p.inner_bbox is not None:
            a, b, c, d = p.inner_bbox
            p.inner_bbox = (a + dx, b + dy, c + dx, d + dy)


def _collides(placed: List[_Placed],
              ink: Dict[Tuple[int, int], str]) -> bool:
    taken = set()
    for p in placed:
        taken |= set(p.ink) | set(p.frame_ink)
    return bool(taken & set(ink))


def _place(specs: List[PartSpec], gap: int = 2) -> List[_Placed]:
    placed: List[_Placed] = []
    for i, spec in enumerate(specs):
        local, w, h, answer, request = _part_local_ink(spec)
        relation = spec.relation
        if relation is not None and relation not in RELATIONS:
            raise ValueError(f"unknown relation {relation!r} "
                             f"(use {RELATIONS})")
        if relation == "between" and i < 2:
            raise ValueError("'between' needs two earlier parts")
        if relation != "between" and spec.anchor2 is not None:
            raise ValueError("anchor2 is only meaningful with "
                             "relation='between'")
        if i == 0:
            if spec.anchor is not None:
                raise ValueError("first part cannot have an anchor")
            if relation not in (None, "inside_frame"):
                raise ValueError(
                    f"first part relation must be None or "
                    f"'inside_frame', got {relation!r}")
            anchor = None
        else:
            anchor_idx = spec.anchor if spec.anchor is not None else i - 1
            if not (0 <= anchor_idx < i):
                raise ValueError(
                    f"part {i} anchor {anchor_idx} must refer to an "
                    f"earlier part (0..{i - 1})")
            if relation is None:
                relation = "below"
            if relation == "between":
                if spec.anchor2 is None:
                    raise ValueError(
                        "'between' needs anchor and anchor2")
                if not (0 <= spec.anchor2 < i) \
                        or spec.anchor2 == anchor_idx:
                    raise ValueError(
                        f"part {i} anchor2 {spec.anchor2} must be an "
                        f"earlier part distinct from anchor")
            anchor = placed[anchor_idx]
            spec = PartSpec(**{**spec.__dict__, "relation": relation,
                               "anchor": anchor_idx})
        frame_ink: Dict[Tuple[int, int], str] = {}
        inner_bbox = None
        if relation == "inside_frame":
            # This part sits inside a frame motif drawn around it;
            # the frame is connecting ink owned by this part.  The
            # framed block is then placed relative to the anchor
            # (below it), or at the origin if first.
            fw, fh = w + 2 * (gap + 1), h + 2 * (gap + 1)
            local_frame = _motif_ink("frame", fw, fh)
            if anchor is None:
                ox, oy = 0, 0
            else:
                ax0, ay0, ax1, ay1 = anchor.bbox
                ox, oy = ax0, ay1 + 1 + gap
            frame_ink = {(ox + x, oy + y): v
                         for (x, y), v in local_frame.items()}
            ix, iy = ox + gap + 1, oy + gap + 1
            ink = {(ix + x, iy + y): v for (x, y), v in local.items()}
            inner_bbox = (ix, iy, ix + w - 1, iy + h - 1)
            bbox = (ox, oy, ox + fw - 1, oy + fh - 1)
        elif anchor is None:
            ink = dict(local)
            bbox = (0, 0, w - 1, h - 1)
        else:
            ax0, ay0, ax1, ay1 = anchor.bbox
            aw, ah = ax1 - ax0 + 1, ay1 - ay0 + 1
            if relation == "below":
                ox, oy = ax0, ay1 + 1 + gap
            elif relation == "above":
                ox, oy = ax0, ay0 - gap - h
            elif relation == "right":
                ox, oy = ax1 + 1 + gap, ay0
            elif relation == "left":
                ox, oy = ax0 - gap - w, ay0
            elif relation == "beside":
                # Beside the anchor: columns disjoint, rows overlap.
                ox, oy = ax1 + 1 + gap, ay0
            elif relation == "between":
                # Inserted between anchor and anchor2: the far
                # side (and everything beyond it) shifts to make
                # room, so the new part lies strictly between.
                other = placed[spec.anchor2]  # type: ignore[index]
                bx0, by0, bx1, by1 = other.bbox
                if ax1 < bx0 or bx1 < ax0:
                    left, right = (anchor, other) if ax1 < bx0 \
                        else (other, anchor)
                    ox, oy = left.bbox[2] + 1 + gap, left.bbox[1]
                    need = ox + w + gap
                    dx = max(0, need - right.bbox[0])
                    if dx:
                        _shift([q for q in placed
                                if q.bbox[0] >= right.bbox[0]], dx, 0)
                elif ay1 < by0 or by1 < ay0:
                    top, bottom = (anchor, other) if ay1 < by0 \
                        else (other, anchor)
                    ox, oy = top.bbox[0], top.bbox[3] + 1 + gap
                    need = oy + h + gap
                    dy = max(0, need - bottom.bbox[1])
                    if dy:
                        _shift([q for q in placed
                                if q.bbox[1] >= bottom.bbox[1]], 0, dy)
                else:
                    raise ValueError(
                        f"part {i}: anchors {spec.anchor} and "
                        f"{spec.anchor2} overlap in both axes; "
                        f"'between' is ambiguous")
            elif relation in ("shared_border", "connected", "touching"):
                # Bounding boxes touch: shared border line, rows
                # overlapping.  Ink cannot collide (disjoint boxes).
                ox, oy = ax1 + 1, ay0
            elif relation == "interleaved":
                # Rows interleave: y-intervals partially overlap
                # (neither contains the other), x-intervals disjoint.
                dy = max(1, ah // 2)
                if dy >= ah:
                    dy = ah - 1
                ox, oy = ax1 + 1 + gap, ay0 + dy
            elif relation == "overlap_bbox":
                # Search an offset whose bounding boxes overlap
                # with positive area while ink cells do not collide.
                found = None
                for dy in range(-(h - 1), ah):
                    for dx in range(-(w - 1), aw):
                        if dx == 0 and dy == 0:
                            continue
                        cand = {(ax0 + dx + x, ay0 + dy + y): v
                                for (x, y), v in local.items()}
                        if not _collides(placed, cand):
                            # Prefer a substantial overlap.
                            ovx = min(ax1, ax0 + dx + w - 1) \
                                - max(ax0, ax0 + dx) + 1
                            ovy = min(ay1, ay0 + dy + h - 1) \
                                - max(ay0, ay0 + dy) + 1
                            score = ovx * ovy
                            if found is None or score > found[0]:
                                found = (score, ax0 + dx, ay0 + dy)
                if found is None:
                    raise ValueError(
                        f"part {i}: no overlapping placement without "
                        f"ink collision against part {spec.anchor}")
                _, ox, oy = found
            else:  # pragma: no cover - relations validated above
                raise ValueError(f"unsupported relation {relation!r}")
            ink = {(ox + x, oy + y): v for (x, y), v in local.items()}
            bbox = (ox, oy, ox + w - 1, oy + h - 1)
        if _collides(placed, ink) or _collides(placed, frame_ink):
            raise ValueError(
                f"part {i} ({spec.kind}, relation {relation!r}) "
                f"collides with ink already placed; choose another "
                f"relation/anchor")
        placed.append(_Placed(spec=spec, ink=ink, bbox=bbox,
                              inner_bbox=inner_bbox,
                              answer_text=answer, request=request,
                              frame_ink=frame_ink))
    # Shift into the positive quadrant.
    min_x = min(p.bbox[0] for p in placed)
    min_y = min(p.bbox[1] for p in placed)
    _shift(placed, -min_x, -min_y)
    return placed


def _relation_holds(parts: Sequence[PlacedPart]) -> List[str]:
    """Verify every stated relation on the placed composition.
    Returns violations ([] = all honored).  Used as a construction
    assertion and in tests."""
    bad: List[str] = []
    for p in parts:
        if p.relation is None:
            continue
        x0, y0, x1, y1 = p.bbox
        if p.relation == "inside_frame":
            if p.inner_bbox is None:
                bad.append(f"part {p.index}: inside_frame, no frame")
                continue
            ix0, iy0, ix1, iy1 = p.inner_bbox
            if not (x0 < ix0 and y0 < iy0 and ix1 < x1 and iy1 < y1):
                bad.append(f"part {p.index}: inner bbox not inside frame")
            if p.anchor is None:
                continue
            a = parts[p.anchor].bbox
            if not (y0 > a[3]):
                bad.append(f"part {p.index}: framed block not below anchor")
            continue
        assert p.anchor is not None
        ax0, ay0, ax1, ay1 = parts[p.anchor].bbox
        if p.relation == "between":
            assert p.anchor2 is not None
            bx0, by0, bx1, by1 = parts[p.anchor2].bbox
            ok = ((ax1 < x0 and x1 < bx0) or (bx1 < x0 and x1 < ax0)
                  or (ay1 < y0 and y1 < by0)
                  or (by1 < y0 and y1 < ay0))
            if not ok:
                bad.append(f"part {p.index}: not between parts "
                           f"{p.anchor} and {p.anchor2}")
            continue
        ok = {
            "below": y0 > ay1,
            "above": y1 < ay0,
            "right": x0 > ax1,
            "left": x1 < ax0,
            "beside": x0 > ax1 and y0 <= ay1 and ay0 <= y1,
            "touching": x0 == ax1 + 1 and y0 <= ay1 and ay0 <= y1,
            "shared_border": x0 == ax1 + 1 and y0 <= ay1 and ay0 <= y1,
            "connected": x0 == ax1 + 1 and y0 <= ay1 and ay0 <= y1,
            "interleaved": x0 > ax1 and y0 > ay0 and y0 <= ay1
                           and y1 > ay1,
            "overlap_bbox": x0 <= ax1 and ax0 <= x1
                            and y0 <= ay1 and ay0 <= y1,
        }[p.relation]
        if not ok:
            bad.append(f"part {p.index}: relation {p.relation!r} to "
                       f"part {p.anchor} not honored "
                       f"(bbox {p.bbox} vs {parts[p.anchor].bbox})")
    return bad


# ---------------------------------------------------------------------------
# Private rules + task assembly
# ---------------------------------------------------------------------------

def _private_rules(ideal: Drawing, color: str) -> Tuple[Rule, ...]:
    """Engine-private constraints pinning the WHOLE composition:
    exclusion cover of every empty cell + exact total + exact count
    per symbol + position pinning of every non-majority symbol
    (counts alone cannot force which remaining cell takes which
    symbol).  Never shown to the model."""
    filled = {(b.x, b.y) for b in ideal.filled_cells()}
    comp: Dict[int, Tuple[Tuple[int, int], ...]] = {}
    for x in range(ideal.width):
        intervals: List[List[int]] = []
        for y in range(ideal.height):
            if (x, y) in filled:
                continue
            if intervals and y == intervals[-1][1] + 1:
                intervals[-1][1] = y
            else:
                intervals.append([y, y])
        comp[x] = tuple((a, b) for a, b in intervals)
    rules: List[Rule] = []
    x = 0
    while x < ideal.width:
        x1 = x
        while x1 + 1 < ideal.width and comp[x1 + 1] == comp[x]:
            x1 += 1
        for (y0, y1) in comp[x]:
            rules.append(Rule("exclusion", rule_params(
                "exclusion", x0=str(x), y0=str(y0),
                x1=str(x1), y1=str(y1))))
        x = x1 + 1
    rules.append(Rule("equal_division", rule_params(
        "equal_division", target="color", values=color,
        each=str(ideal.n_filled))))
    used = ideal.symbols_used()
    for sym in used:
        rules.append(Rule("count", rule_params(
            "count", target="symbol", value=sym,
            n=str(ideal.count_by_symbol(sym)), op="==")))
    if len(used) > 1:
        majority = max(used, key=ideal.count_by_symbol)
        for b in ideal.filled_cells():
            if b.symbol != majority:
                rules.append(Rule("position", rule_params(
                    "position", x=str(b.x), y=str(b.y),
                    color=b.color, symbol=b.symbol)))
    return tuple(rules)


@dataclass
class CompositionalTask:
    """One compositional task: engine Task + placed parts.
    ``parts[i].answer_text`` is engine-private for computed parts;
    ``prompt`` is the only text a model sees."""
    task: Task
    parts: Tuple[PlacedPart, ...]
    color: str = "red"

    @property
    def prompt(self) -> str:
        return self.task.prompt

    @property
    def ideal(self) -> Drawing:
        return self.task.ideal

    def plain_rows(self) -> Tuple[str, ...]:
        reverse: Dict[str, str] = {}
        for p in self.parts:
            reverse[p.internal_symbol] = p.symbol
            if p.internal_dot and p.dot_symbol:
                reverse[p.internal_dot] = p.dot_symbol
        return tuple(
            "".join(reverse.get(b.symbol, b.symbol)
                    if b is not None else "." for b in row)
            for row in self.ideal.cells)

    def verify_compositional_answer(
            self, answer: str) -> CompositionalResult:
        """Score a plain-grid answer JOINTLY: headline verdict on
        the whole composition (one part wrong => verdict 0), with
        per-part diagnostics localising the wrong part(s)."""
        width, height = self.task.width, self.task.height
        lines = [ln.rstrip("\n") for ln in answer.strip("\n").split("\n")]
        issues: List[str] = []
        if len(lines) != height:
            issues.append(f"answer has {len(lines)} lines, "
                          f"expected {height}")
        plain_to_internal: Dict[str, str] = {}
        for p in self.parts:
            plain_to_internal[p.symbol] = p.internal_symbol
            if p.dot_symbol and p.internal_dot:
                plain_to_internal[p.dot_symbol] = p.internal_dot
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
                                  f"not allowed")
                    continue
                blocks.append(Block(x=x, y=y, color=self.color,
                                    symbol=plain_to_internal[ch]))
        drawing = Drawing.from_cells(width, height, blocks)
        write = verify_drawing(self.task, drawing)
        # Content/form diagnostics on the whole grid (form slips
        # zero the verdict, content stays measured separately).
        write.content_cells_total = width * height
        write.content_cells_matching = sum(
            1 for y in range(height) for x in range(width)
            if drawing.cells[y][x] == self.ideal.cells[y][x])
        write.content_score = (write.content_cells_matching
                               / write.content_cells_total)
        if issues:
            write.verdict = 0.0
            write.result = 0.0
            write.form_issues = issues + list(write.form_issues)
            write.form_issue_count = len(write.form_issues)
            write.form_score = max(0.0, 1.0 - len(issues)
                                   / max(1, height))
        per_part = []
        for p in self.parts:
            x0, y0, x1, y1 = p.bbox
            cells_total = (x1 - x0 + 1) * (y1 - y0 + 1)
            cells_matching = sum(
                1 for y in range(y0, y1 + 1)
                for x in range(x0, x1 + 1)
                if drawing.cells[y][x] == self.ideal.cells[y][x])
            ink_matching = sum(
                1 for (x, y), tok in p.ink.items()
                if drawing.cells[y][x] is not None
                and drawing.cells[y][x].symbol == tok)
            per_part.append(PartDiagnostic(
                index=p.index, kind=p.kind,
                correct=(cells_matching == cells_total
                         and ink_matching == len(p.ink)),
                ink_matching=ink_matching, ink_total=len(p.ink),
                cells_matching=cells_matching,
                cells_total=cells_total,
                error_cells=cells_total - cells_matching))
        return CompositionalResult(write=write,
                                   per_part=tuple(per_part),
                                   form_issues=issues)


def leak_check_compositional(comp: CompositionalTask) -> List[str]:
    """Prompt leak audit.  A computed (arithmetic) part's answer
    must not be stated: it is searched as a standalone number in
    the prompt's CONTENT sentences (structural sentences -- grid
    size, bounding boxes, filled count, answer format -- are
    masked, because a coordinate/count coincidentally equal to the
    answer is not the answer being stated; the generator
    additionally prefers operands whose answer appears nowhere in
    the full prompt).  No ideal row may appear in the prompt.
    Letter/word/text/number parts name their text: that is the
    question, not a leak (the bitmap is never stated)."""
    leaks: List[str] = []
    content = " ".join(p.request for p in comp.parts)
    for p in comp.parts:
        if p.kind == "arithmetic" and p.answer_text is not None:
            if re.search(rf"(?<!\d){re.escape(p.answer_text)}(?!\d)",
                         content):
                leaks.append(f"arithmetic answer {p.answer_text!r} "
                             f"appears in prompt content")
    for row in comp.plain_rows():
        if row.strip(".") and row in comp.prompt:
            leaks.append("ideal row appears in prompt")
            break
    return leaks


_RELATION_TEXT = {
    "above": "above part {a}",
    "below": "below part {a}",
    "left": "to the left of part {a}",
    "right": "to the right of part {a}",
    "inside_frame": "inside a frame border",
    "interleaved": "with rows interleaved with part {a} "
                   "(row ranges partially overlap, columns disjoint)",
    "shared_border": "sharing a border with part {a} "
                     "(composition blocks touch, rows overlap)",
    "connected": "connected to part {a} by a shared border "
                 "(composition blocks touch, rows overlap)",
    "overlap_bbox": "with composition block overlapping part "
                    "{a}'s composition block (ink cells never "
                    "collide)",
    "beside": "beside part {a} (columns disjoint, rows overlap)",
    "touching": "touching part {a} (composition blocks touch, "
                "rows overlap)",
    "between": "between part {a} and part {b}",
}


def _assemble(specs: List[PartSpec], *, seed: int, task_id: str,
              width: Optional[int], height: Optional[int],
              padding: int, color: str, certify: bool,
              public_count: bool) -> CompositionalTask:
    if not specs:
        raise ValueError("a composition needs at least one part")
    placed = _place(specs)
    comp_w = max(p.bbox[2] for p in placed) + 1
    comp_h = max(p.bbox[3] for p in placed) + 1
    grid_w = width if width is not None else comp_w + 2 * padding
    grid_h = height if height is not None else comp_h + 2 * padding
    if comp_w > grid_w or comp_h > grid_h:
        raise ValueError(
            f"composition needs {comp_w}x{comp_h}, grid is "
            f"{grid_w}x{grid_h}; enlarge the grid (never clipped)")
    _shift(placed, (grid_w - comp_w) // 2, (grid_h - comp_h) // 2)
    blocks: List[Block] = []
    parts: List[PlacedPart] = []
    for i, p in enumerate(placed):
        internal = _internal_token(p.spec.symbol)
        internal_dot = (_internal_token(p.spec.dot_symbol)
                        if p.spec.dot_symbol else None)
        ink: Dict[Tuple[int, int], str] = {}
        for (x, y), cls in p.ink.items():
            tok = internal if cls == "#" else (internal_dot or internal)
            ink[(x, y)] = tok
            blocks.append(Block(x=x, y=y, color=color, symbol=tok))
        for (x, y) in p.frame_ink:
            ink[(x, y)] = internal
            blocks.append(Block(x=x, y=y, color=color, symbol=internal))
        parts.append(PlacedPart(
            index=i, kind=p.spec.kind, request=p.request,
            answer_text=p.answer_text, relation=p.spec.relation,
            anchor=p.spec.anchor, symbol=p.spec.symbol,
            dot_symbol=p.spec.dot_symbol, internal_symbol=internal,
            internal_dot=internal_dot, bbox=p.bbox,
            inner_bbox=p.inner_bbox, ink=ink,
            anchor2=p.spec.anchor2, language=p.spec.language))
    ideal = Drawing.from_cells(grid_w, grid_h, blocks)
    violations = _relation_holds(parts)
    if violations:
        raise ValueError(f"layout violated its relations: {violations}")
    rules = _private_rules(ideal, color)
    symbols = tuple(sorted({b.symbol for b in ideal.filled_cells()}))
    unique, method = False, "compositional-construction"
    detail = ("ideal is the whole composition, correct by "
              "construction; private constraints pin the whole grid "
              "cell for cell; headline verdict is joint")
    if certify:
        t0 = time.time()
        result = prove_unique(rules, ideal, grid_w, grid_h,
                              [color], list(symbols))
        if result.status == "proven":
            unique = True
            method = "propagation(private-constraints)"
            detail += f"; prove_unique certified in {time.time()-t0:.2f}s"
        else:
            detail += (f"; prove_unique status={result.status} "
                       f"(not certified at this size)")
    # Prompt-only fairness fix mirrored from Rust (2026-12-20):
    # composition block (not ink bounding box), literal dot
    # statement per part, glyph conventions, motif geometry.
    sentences = [
        f"Draw ONE composition of {len(parts)} part(s) on a "
        f"{grid_w} by {grid_h} grid, x from 0 to {grid_w - 1} left "
        f"to right, y from 0 to {grid_h - 1} top to bottom. "
        "The parts form a single drawing and are verified "
        "together as one composition, not separately. Each "
        "part's composition block is the rectangle occupied by "
        "the part, including any empty rows or columns at its "
        "edges; ink need not touch all four sides of a part's "
        "block. Every cell not filled by a part or a frame "
        "border is empty."]
    for p, placed_part in zip(parts, placed):
        x0, y0, x1, y1 = p.bbox
        has_dot_ink = any(cls == "o"
                          for cls in placed_part.ink.values())
        if p.dot_symbol and has_dot_ink:
            sym = (f"using only the symbol {p.symbol!r} for the "
                   f"body and {p.dot_symbol!r} for dots")
        elif has_dot_ink:
            sym = (f"using only the symbol {p.symbol!r}; the "
                   "glyphs' dot cells are drawn with the same "
                   f"symbol {p.symbol!r} as the body and are not "
                   "distinguished from body cells")
        else:
            sym = (f"using only the symbol {p.symbol!r}; there "
                   "are no dot cells in this part")
        rel = ""
        if p.relation is not None:
            rel = ", " + _RELATION_TEXT[p.relation].format(
                a=p.anchor, b=p.anchor2)
            if p.relation == "inside_frame" and p.anchor is not None:
                rel += f", the framed block below part {p.anchor}"
        inner = ""
        if p.inner_bbox is not None:
            ix0, iy0, ix1, iy1 = p.inner_bbox
            inner = (f" The frame border is the rectangle x {x0} to "
                     f"{x1}, y {y0} to {y1}, drawn with the symbol "
                     f"{p.symbol!r}; the part itself occupies the "
                     f"block x {ix0} to {ix1}, y {iy0} to {iy1}, "
                     "including any empty rows or columns at its "
                     "edges.")
        if p.kind == "motif":
            motif = placed_part.spec.motif or "frame"
            geometry = {
                "frame": "the border cells of its block are filled and its interior cells are empty in this part",
                "diamond": "a cell at offset (dx, dy) from the block's top-left corner is filled exactly when the absolute difference between one and (the absolute value of dx minus cx, divided by cx, plus the absolute value of dy minus cy, divided by cy) is less than thirty-four hundredths, where cx is half of (the block width minus one) and cy is half of (the block height minus one), each at least one",
                "cross": "the middle column and the middle row of its block are filled (the column and row whose offsets from the block's top-left corner are the block width and height divided by two, rounded down) and its other cells are empty in this part",
                "checker": "cells whose offsets from the block's top-left corner sum to an even number are filled and its other cells are empty in this part",
                "triangle": "the whole bottom row of its block is filled, and in each row at offset dy from the block's top, cells are also filled at horizontal offset floor((the block width minus one) times dy divided by (the block height minus one)) and at that offset's mirror image in the block; its other cells are empty in this part",
            }.get(motif, "every other row of its block is filled starting with the top row, and its other rows are empty in this part")
            conventions = f" Motif geometry: {geometry}."
        else:
            answer = p.answer_text or ""
            arabic_set = set(ARABIC_GLYPHS)
            has_arabic = any(ch in arabic_set for ch in answer)
            has_non_arabic = any(ch != " " and ch not in arabic_set
                                 for ch in answer)
            if has_arabic and has_non_arabic:
                cell_sizes = ("Arabic glyph cells are seven base "
                              "pixels wide by nine tall and other "
                              "glyph cells are five base pixels "
                              "wide by seven tall")
            elif has_arabic:
                cell_sizes = ("each glyph cell is seven base "
                              "pixels wide by nine tall")
            else:
                cell_sizes = ("each glyph cell is five base "
                              "pixels wide by seven tall")
            direction = (
                "Arabic letters are drawn in their isolated forms "
                "and the characters are laid out right to left "
                "(the first character is rightmost) with glyphs "
                "not mirrored" if has_arabic else
                "the characters are laid out left to right (the "
                "first character is leftmost)")
            scale_word = _spell_number(max(placed_part.spec.scale, 0))
            conventions = (
                " Glyph conventions for this part: each character "
                "is drawn in the conventional block-letter form "
                f"of a fixed pixel font; {cell_sizes}; the scale "
                f"factor is {scale_word}, so each base pixel "
                f"becomes a {scale_word} by {scale_word} block of "
                "cells; adjacent glyph cells are separated by "
                "exactly one blank base-pixel column (scaled "
                "with the glyphs) and glyph cells are "
                "bottom-aligned within the part's block; "
                f"{direction}.")
        sentences.append(
            f"Part {p.index}: {p.request}, {sym}{rel}; its "
            f"composition block is exactly x {x0} to {x1}, y {y0} "
            f"to {y1}.{inner}{conventions}")
    if public_count:
        sentences.append(f"Exactly {ideal.n_filled} cells are filled "
                         f"in total; every other cell is empty.")
    sentences.append(
        f"Answer with exactly {grid_h} lines of exactly {grid_w} "
        f"characters each: the part's filled symbol where a cell is "
        f"filled, '.' where it is empty. No other text.")
    prompt = " ".join(sentences)
    n_position = sum(1 for r in rules if r.kind == "position")
    task = Task(
        task_id=task_id, seed=seed, width=grid_w, height=grid_h,
        shape_kind="irregular", symbol_mode="constrained",
        allowed_symbols=symbols, allowed_colors=(color,),
        rules=rules, ideal=ideal,
        description="COMPOSITIONAL " + "; ".join(
            f"{p.kind}:{p.answer_text!r}@{p.bbox}" for p in parts),
        prompt=prompt, unique=unique, uniqueness_method=method,
        uniqueness_detail=detail,
        position_rule_fraction=(n_position / len(rules) if rules else 0.0),
        global_only_unique=unique)
    comp = CompositionalTask(task=task, parts=tuple(parts), color=color)
    leaks = leak_check_compositional(comp)
    if leaks:
        raise RuntimeError(f"compositional task leaks: {leaks}")
    return comp


# ---------------------------------------------------------------------------
# Seed-driven generator: random mix, random relations
# ---------------------------------------------------------------------------

def _random_part(rng: random.Random, kind: str, symbol: str,
                 languages: Sequence[str] = LANGUAGES,
                 force_language: Optional[str] = None) -> PartSpec:
    dot = None
    # Scale axis: short parts are sometimes drawn at scale 2.
    scale = 2 if rng.random() < 0.22 else 1
    if kind in ("letter", "word", "text"):
        language = force_language or rng.choice(list(languages))
        if kind == "letter":
            ch = rng.choice(ARABIC_GLYPHS if language == "ar"
                            else LATIN_LETTERS)
            if ch in ARABIC_GLYPHS:
                dot = "-" if symbol != "-" else "+"
            return PartSpec(kind=kind, text=ch, symbol=symbol,
                            dot_symbol=dot, language=language,
                            scale=scale)
        pool = (WORDS_BY_LANGUAGE if kind == "word"
                else TEXTS_BY_LANGUAGE)[language]
        text = rng.choice(pool)
        if any(c in ARABIC_GLYPHS for c in text):
            dot = "-" if symbol != "-" else "+"
        if len(text) > 4:
            scale = 1
        return PartSpec(kind=kind, text=text, symbol=symbol,
                        dot_symbol=dot, language=language,
                        scale=scale)
    if kind == "number":
        n = rng.randint(2, 4)
        text = str(rng.randint(10 ** (n - 1), 10 ** n - 1))
        return PartSpec(kind=kind, text=text, symbol=symbol,
                        scale=scale if len(text) <= 3 else 1)
    if kind == "arithmetic":
        op = rng.choice(("+", "-", "*"))
        if op == "*":
            a, b = rng.randint(12, 99), rng.randint(12, 99)
        elif op == "+":
            a, b = rng.randint(101, 999), rng.randint(101, 999)
        else:
            a = rng.randint(201, 999)
            b = rng.randint(101, a - 1)
        return PartSpec(kind=kind, a=a, b=b, op=op, symbol=symbol)
    # motif
    return PartSpec(kind=kind, motif=rng.choice(MOTIFS),
                    width=rng.choice((11, 13, 15, 17, 19, 21)),
                    height=rng.choice((7, 9, 11, 13)),
                    symbol=symbol)


def generate_compositional_task(
        seed: int, width: Optional[int] = None,
        height: Optional[int] = None, n_parts: Optional[int] = None,
        kinds: Optional[Sequence[str]] = None,
        languages: Optional[Sequence[str]] = None,
        symbols: Optional[Sequence[str]] = None,
        color: str = "red", padding: int = 2,
        certify: bool = True,
        public_count: bool = True) -> CompositionalTask:
    """Seed-driven compositional task: randomly mixes part kinds
    (sometimes one part, sometimes several intertwined), random
    relations, random symbols.  Deterministic in ``seed``.  If a
    grid size is given and a drawn composition does not fit, the
    draw is retried from the same seeded stream (never clipped);
    after 200 attempts a ValueError is raised."""
    if not isinstance(seed, int) or isinstance(seed, bool) or seed < 0:
        raise ValueError(f"seed must be a non-negative integer, got {seed!r}")
    kind_pool = tuple(kinds) if kinds is not None else KINDS
    if not kind_pool or any(k not in KINDS for k in kind_pool):
        raise ValueError(f"kinds must be a non-empty subset of {KINDS}")
    if n_parts is not None and n_parts < 1:
        raise ValueError("n_parts must be >= 1")
    language_pool = tuple(languages) if languages is not None \
        else LANGUAGES
    if not language_pool or any(l not in LANGUAGES
                                for l in language_pool):
        raise ValueError(f"languages must be a non-empty subset of "
                         f"{LANGUAGES}")
    symbol_pool = tuple(symbols) if symbols is not None \
        else SYMBOL_PALETTE
    if not symbol_pool:
        raise ValueError("symbols alphabet must be non-empty")
    for sym in symbol_pool:
        _validate_symbol(sym)
    rng = random.Random(seed)
    last_error: Optional[Exception] = None
    for _attempt in range(200):
        n = n_parts if n_parts is not None else rng.choices(
            (1, 2, 3, 4, 5), weights=(1, 3, 4, 3, 2))[0]
        chosen = [rng.choice(kind_pool) for _ in range(n)]
        if n >= 2 and len(set(kind_pool)) >= 2 \
                and len(set(chosen)) == 1:
            # A composition mixes kinds when the pool allows it.
            chosen[-1] = rng.choice(
                [k for k in kind_pool if k != chosen[0]])
        part_symbols = [rng.choice(symbol_pool) for _ in range(n)]
        specs: List[PartSpec] = []
        for i, kind in enumerate(chosen):
            spec = _random_part(rng, kind, part_symbols[i],
                                languages=language_pool)
            specs.append(spec)
        # Language mixing: with Arabic and a Latin language both
        # allowed and at least two linguistic parts, the
        # composition spans both scripts (Mohamed generalization).
        linguistic = [i for i, sp in enumerate(specs)
                      if sp.kind in ("letter", "word", "text")]
        if len(linguistic) >= 2 and "ar" in language_pool \
                and any(l in language_pool for l in ("en", "de")):
            langs = [specs[i].language for i in linguistic]
            latin = [l for l in language_pool if l in ("en", "de")]
            if "ar" not in langs:
                i = linguistic[-1]
                specs[i] = _random_part(
                    rng, specs[i].kind, specs[i].symbol,
                    force_language="ar")
            elif all(l == "ar" for l in langs):
                i = linguistic[-1]
                specs[i] = _random_part(
                    rng, specs[i].kind, specs[i].symbol,
                    force_language=rng.choice(latin))
        for i, spec in enumerate(specs):
            if i == 0:
                if rng.random() < 0.18:
                    spec.relation = "inside_frame"
            elif i >= 2 and rng.random() < 0.12:
                spec.relation = "between"
                spec.anchor, spec.anchor2 = 0, i - 1
            else:
                spec.relation = rng.choice(
                    ("below", "below", "right", "above", "left",
                     "beside", "touching", "inside_frame",
                     "interleaved", "shared_border",
                     "overlap_bbox", "connected"))
                spec.anchor = rng.randrange(i)
        try:
            comp = _assemble(
                specs, seed=seed,
                task_id=f"compositional-{seed}",
                width=width, height=height, padding=padding,
                color=color, certify=certify,
                public_count=public_count)
        except (ValueError, RuntimeError) as exc:
            last_error = exc
            continue
        # Prefer (but do not require) an arithmetic answer that
        # appears nowhere in the full prompt, coordinates included.
        answers = [p.answer_text for p in comp.parts
                   if p.kind == "arithmetic"]
        if any(re.search(rf"(?<!\d){re.escape(a)}(?!\d)", comp.prompt)
               for a in answers if a):
            last_error = ValueError("arithmetic answer coincides "
                                    "with a prompt number; redraw")
            continue
        return comp
    raise ValueError(
        f"no compositional task for seed {seed} fits "
        f"{width}x{height} after 200 draws: {last_error}")


def generate_compositional_custom(
        parts: Sequence[object], seed: int = 0,
        width: Optional[int] = None, height: Optional[int] = None,
        color: str = "red", padding: int = 2, certify: bool = True,
        public_count: bool = True) -> CompositionalTask:
    """Custom multi-part composition from an explicit spec list
    (dicts or PartSpec).  Validates kinds, glyphs, relations,
    anchors, symbols, arithmetic, and ink overlap; ambiguous or
    unsupported specs are rejected with ValueError, never silently
    repaired."""
    specs: List[PartSpec] = []
    for entry in parts:
        if isinstance(entry, PartSpec):
            specs.append(PartSpec(**entry.__dict__))
        elif isinstance(entry, dict):
            specs.append(PartSpec.from_dict(entry))
        else:
            raise ValueError(f"part spec must be a dict or PartSpec, "
                             f"got {type(entry).__name__}")
    if not specs:
        raise ValueError("custom composition needs at least one part")
    return _assemble(specs, seed=seed,
                     task_id=f"compositional-custom-{seed}",
                     width=width, height=height, padding=padding,
                     color=color, certify=certify,
                     public_count=public_count)


# ---------------------------------------------------------------------------
# Infinite variety in practice: measurement + parameter counting
# ---------------------------------------------------------------------------

def measure_distinctness(n_seeds: int = 200, start_seed: int = 0,
                         **kwargs: object) -> Dict[str, object]:
    """Generate ``n_seeds`` tasks and count distinct ideals /
    prompts and collisions.  Certification is off by default here
    (distinctness does not need it; pass certify=True to override).
    This is an empirical measurement, not a proof: the proof of
    infinitude is lean/Infinitude.lean, and fixed-parameter
    corners DO collide (see module docstring)."""
    kwargs.setdefault("certify", False)
    ideals, prompts = set(), set()
    for seed in range(start_seed, start_seed + n_seeds):
        comp = generate_compositional_task(seed, **kwargs)  # type: ignore[arg-type]
        digest = hashlib.sha256(
            "\n".join(comp.plain_rows()).encode()).hexdigest()
        ideals.add((comp.task.width, comp.task.height, digest))
        prompts.add(comp.prompt)
    return {"n_seeds": n_seeds,
            "distinct_ideals": len(ideals),
            "distinct_prompts": len(prompts),
            "ideal_collisions": n_seeds - len(ideals),
            "prompt_collisions": n_seeds - len(prompts)}


def parameter_space_estimate() -> Dict[str, object]:
    """Counting estimate of the generator's parameter space.

    Exact counts of the choice sets the seeded generator draws
    from.  ``three_part_skeleton`` multiplies the per-part choice
    counts for one fixed kind triple (word + arithmetic + motif)
    with relations/anchors/symbols: it counts parameter
    combinations, NOT proven-distinct ideals (different parameters
    can in principle yield the same ideal, e.g. arithmetic pairs
    with equal results -- their prompts still differ).  The proven
    infinitude lower bound is in lean/Infinitude.lean; empirical
    distinctness is measure_distinctness()."""
    letter_choices = len(LATIN_LETTERS) + len(ARABIC_GLYPHS)
    arithmetic_choices = (88 * 88          # * : 12..99 x 12..99
                          + 899 * 899      # + : 101..999 squared
                          + sum(a - 101 for a in range(201, 1000)))
    motif_choices = len(MOTIFS) * 6 * 4    # motif x widths x heights
    per_kind = {"letter": letter_choices, "word": len(WORDS),
                "number": 90 + 900 + 9000,
                "arithmetic": arithmetic_choices,
                "text": len(TEXTS), "motif": motif_choices}
    relations = 12        # weighted relation draw (11 distinct
    #                     # + between, when >= 2 anchors exist)
    symbols = len(SYMBOL_PALETTE)
    skeleton = (per_kind["word"] * per_kind["arithmetic"]
                * per_kind["motif"]
                * relations ** 2 * 2        # relations + anchor of 3rd
                * symbols * (symbols - 1) * (symbols - 2))
    return {"per_kind_choices": per_kind,
            "n_parts_choices": 5,
            "relation_choices_per_part": relations,
            "symbol_choices": symbols,
            "three_part_skeleton_combinations": skeleton,
            "note": "parameter combinations, not proven-distinct "
                    "ideals; seeds are unbounded and n_parts / "
                    "grid size / operand ranges in custom specs "
                    "are unbounded, so the space is infinite "
                    "(lean/Infinitude.lean)"}
