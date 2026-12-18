"""Held-out measurement: make premise X a MEASURED number.

The restated pin (Lean ``AuditConditional`` §§7-9, Round 4) needs
the checkable premise X -- the model's measured advantage on the
issued family over a held-out family -- but the engine performed
NO held-out measurement at all, so X was unmeasurable in any run
(Round 4 refutation 1). This module builds the measurement.

A TASK SCHEMA is the task's (shape family, rule kinds,
symbol alphabet, colour alphabet). Two schemas are DISJOINT when
the shape families differ, the rule-kind sets are disjoint, the
symbol alphabets are disjoint AND the colour alphabets are
disjoint -- so a solver cannot transfer a memorized schema from
an issued task to a held-out task: nothing it memorized about
an issued task's shape, rules, or labels even applies to a
held-out task. A held-out FAMILY is schema-disjoint from the
issued family when EVERY issued/held-out pair is disjoint
(``families_schema_disjoint`` checks this on the ACTUAL issued
tasks, never on the request that built them).

CONSTRUCTION (``build_held_out_pair``): the issued and held-out
families are generated with disjoint specifications (see
``ISSUED_FAMILY_SPEC`` / ``HELD_OUT_FAMILY_SPEC``) and every
candidate is CHECKED against the other family's schema before
it is accepted -- disjointness is verified on the issued task,
not assumed from the request, because the generator's
uniqueness loop and difficulty-floor repair ADD discriminating
rules of kinds outside the requested set. A candidate that
fails the check is discarded and the next seed is tried; if
no disjoint pair is found within ``max_attempts`` the build
RAISES RuntimeError -- a failed build, never a silently
non-disjoint family.

HONEST LIMIT, MEASURED (2026-12-09): schema-disjointness and
uniqueness-certification CONFLICT in this generator. With
``unique_loop=True`` the uniqueness loop's discriminators range
over all rule kinds, so the issued tasks gain kinds outside
their requested set (measured sweep, seeds 41-46: issued
count/percentage tasks gained adjacency_ban, position,
exclusion, symmetry, tiling; held-out symmetry/tiling tasks
gained count, exclusion, equal_division) and NO disjoint pair
was achievable. The builder therefore defaults to
``unique_loop=False`` (measurement families, method
``"not-checked"``): the held-out total is a verdict-sum over
tasks whose uniqueness was not certified, which is exactly
what the Lean family score sums (a per-task score, with no
uniqueness premise). A caller may pass ``unique_loop=True``
and the build will raise honestly if disjointness cannot be
achieved within the attempt budget.

MEASUREMENT (``measure_held_out``): a solver is any callable
``task -> Drawing`` (a model, a baseline, a test double). The
engine runs it on every task of both families, scores each
drawing with the ONE verifier (``verify_drawing``, binary
verdict), and reports:

* ``issued_total`` -- the solver's verdict-sum on the issued
  family (its issued-family total, Lean ``acFamScore σ F``);
* ``held_out_total`` -- the solver's verdict-sum on the
  held-out family (its held-out total, Lean ``acMeasuredL``).
  It is a MEASURED total, not a latent level: whether it
  equals a latent L in the additive bundle model is the
  EXPLICIT NAMED PREMISE hH (manager's binding Round 5
  decision -- see below), never a definition;
* ``measured_spec`` -- issued minus held-out (Lean
  ``acMeasuredSpec``): the solver's measured advantage on the
  issued family, i.e. what it gains from the issued schemas;
* ``audit_gain_total`` -- the SUM of the per-task audit gains
  (``shortcut_gain``, each in [0,1]) over the issued family:
  the threshold g for X, in the same family-total units as
  the spec (a sum over the family, like the spec -- not the
  max; see ``research/radical-engine-design.md`` §9 for the
  agreed definitions and the coordination note for the proof
  side, whose Bridge models the gain per task). THE
  aggregation is defined once, in
  ``engine/shortcut_audit.py`` (``family_audit_gain``: family
  gain = SUM over tasks of per-task gains, each per-task gain
  = max over the nine baselines of the rules share); this
  module calls that function and computes NO aggregation of
  its own. Max-of-sums is used nowhere in the engine
  (Round 6: verification §H2 -- it disagrees with sum-of-maxes
  on the witness (1,0)/(0,1), 2 vs 1). THE BOUNDARY, EXACT
  (Round 7 -- red §R31, ``red6_fix_boundary``): sum-of-maxes
  EQUALS max-of-sums IFF one baseline dominates pointwise --
  its per-task gain is >= every other baseline's on EVERY
  task; the moment the winner varies across tasks the two
  separate. THE LOOSENING, QUANTIFIED (Round 7 -- red §R31,
  ``red6_fix_loosens_unbounded``, ``red6_sumMax_frankenstein``):
  for EVERY K >= 1 a spec K+1/2 passes the sum-of-maxes
  threshold 2K and fails the max-of-sums threshold K; each
  baseline totals K while the audit credits 2K, and the gap
  grows without bound with the family. DECISION (coordinator,
  Round 7, binding): KEEP sum-of-maxes as the ONE aggregation
  everywhere; the pin is honest in sum-of-maxes units with
  the loosening stated, not hidden. See
  ``engine/shortcut_audit.py``'s module docstring and
  ``tests/test_shortcut_audit.py::TestR31Loosening``.
* ``x_holds`` -- premise X as a measured Boolean:
  ``0 <= measured_spec <= audit_gain_total`` (Lean
  ``acCheckX``). When X is False the pin does not hold and
  the measurement SAYS so; X is never assumed.

EQUAL LENGTHS, ENFORCED (Round 7 -- red §R30,
``red6_hH_hX_iff_hcover_needs_hlen``): the Lean biconditional
hH+hX ⟺ hcover needs EQUAL-LENGTH families -- with |F| = 1,
|Hf| = 9 the spec-sum is 0 (hcover HOLDS at g = 0) while the
measured spec is -800 (X FAILS), so the biconditional cannot
be applied to unequal-size runs. The engine therefore ENFORCES
equal lengths: ``build_held_out_pair`` and ``measure_held_out``
raise ValueError on unequal family sizes (raising, not
padding: padding would fabricate tasks). Every run the engine
performs now literally satisfies the Lean premise ``hlen``.

RULE-FREE TASKS, REJECTED (Round 7 -- red §R30,
``red6_schema_disjoint_shared_empty_task``): a rule-free task
⟨[],[]⟩ sits in BOTH schema-disjoint families -- a task with
no rules has empty schema and is "disjoint" with everything,
so schema-disjointness does not imply "no shared task". The
builder DISCARDS rule-free candidates and ``measure_held_out``
raises ValueError on any rule-free task in either family: a
task with no rules is degenerate and never enters a run.

REPEATED EXAMS / FLUCTUATION (Round 7 -- Mohamed's idea,
``measure_held_out_repeated``): the Lean fluctuation bound
(``lean/Fluctuation.lean``, ``fl_luck_bound`` /
``fl_mean_luck_bound``) is conditional on the empirical
premise ``hInd`` (independence scaling) and the Round 6 engine
measured NO fluctuation -- one pair per call. This module now
measures it: n fresh held-out pairs (fresh seeds, disjoint
seed ranges), per-exam held-out totals recorded, sample mean,
population variance (Lean ``flVar``), standard error (the
1/√n scaling, Lean ``flMeanVar``) and the Chebyshev luck bound
(Lean ``flLuckBound`` with σ² = the measured per-exam
variance). Each exam records its seed and whether its families
were schema-disjoint, so the independence claim behind ``hInd``
is checkable from the output. n = 1 degenerates honestly:
variance 0, standard error and luck bound None, and the result
is flagged NOT a fluctuation measurement -- a single exam
cannot measure fluctuation, and the function never presents
it as one. The bound is MEASURED (it carries n and the
per-exam values); no unmeasured bound is ever presented as
measured. MEANING RESTATED (Round 8 -- red R37n/R37o): the
number called ``luck_bound`` is a VARIANCE statistic, not a
measured luck bound. The engine records per-exam held-out
totals; it has NO luck list, so it cannot discharge the Lean
premise ``hInd`` (the realized luck list obeys the
independence scaling), and no Lean interface theorem connects
this output to ``fl_mean_luck_bound``. For a constant scorer
σ² = 0, so the bound reads 0.0 -- while ``hInd`` is FALSE for
a constant-100 scorer (Lean ``RedCounterexamples`` R37n) and
``flLuckBound 0 n δ = 0`` (R37o). A zero bound is a statement
about variance (dispersion), not about luck: a scorer can be
perfectly stable and perfectly wrong. The field name and units
are kept exactly as the Lean mapping needs them (``n``,
per-exam totals, ``delta`` in held-out-total units), so that
IF the proof side proves an interface theorem -- or proves
``hInd`` cannot be discharged from engine output -- this
output already supplies, or already fails to supply, exactly
what the theorem's premises need. Until then the bound is
reported as variance, never as measured luck. The honest limit
stands: stability rules out LUCK, not systematic narrow skill (Lean ``fl_stable_wrong_r18b``) --
a zero-fluctuation, high-score run is precision, not accuracy.

What the engine does NOT do: it does not prove hH -- the
identification of the held-out total with a latent L in the
additive bundle model. MANAGER'S BINDING DECISION (Round 5
gate, recorded in Lean ``Bridge.lean`` and
``AuditConditional.lean``): the definitional reading is
REJECTED -- it redefines the goalpost (Mohamed's L is general
intelligence, not "score on held-out tasks"). hH stays an
EXPLICIT NAMED PREMISE, and whether held-out performance
actually tracks general intelligence stays an EMPIRICAL
question for the decisive transfer experiment, not something
defined away. The engine supplies the measured totals and X,
and the proof side owns hH as a named premise. What the
engine DOES do is make X measurable in a real run, which is
what Round 4 lacked. (Round 8 correction: this paragraph
previously stated the rejected definitional reading as if it
stood; that was a defect against the binding decision, now
removed -- see ``tests/test_held_out.py``,
``TestDefinitionalReadingRejected``.)

A solver that raises on a task is recorded in ``errors``
(task id + exception) and scores 0.0 on that task -- a failed
operation is recorded as an error, never faked as a score.
"""

from __future__ import annotations

import math
import random
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Tuple

from .blocks import Drawing
from .drawing import generate_task
from .shortcut_audit import family_audit_gain
from .verify import verify_drawing

__all__ = [
    "ISSUED_FAMILY_SPEC",
    "HELD_OUT_FAMILY_SPEC",
    "TaskSchema",
    "task_schema",
    "schemas_disjoint",
    "families_schema_disjoint",
    "HeldOutMeasurement",
    "build_held_out_pair",
    "measure_held_out",
    "measure_held_out_pair",
    "RepeatedHeldOutMeasurement",
    "repeated_exam_stats",
    "measure_held_out_repeated",
]

#: The issued family's generation specification: 3x3 cross,
#: count/percentage rules, red/blue colours, -/* symbols,
#: constrained mode (unconstrained mode would add the letters
#: A-D to the symbol alphabet and break alphabet disjointness).
ISSUED_FAMILY_SPEC: Dict[str, Any] = {
    "width": 3,
    "height": 3,
    "shape_kind": "cross",
    "rule_kinds": ("count", "percentage"),
    "n_rules": 2,
    "symbol_mode": "constrained",
    "colors": ("red", "blue"),
    "symbols": ("-", "*"),
}

#: The held-out family's generation specification: 5x5 solid
#: rectangle, tiling/equal-division rules, green/yellow colours,
#: #/+ symbols, constrained mode. Every component is disjoint
#: from the issued specification's -- and every generated
#: candidate is still CHECKED against the issued tasks before
#: acceptance (see ``build_held_out_pair``), because the
#: generator can add discriminating rules outside the request.
#: NOTE (Round 5, measured): the first held-out specification
#: tried (symmetry/tiling) was VACUOUSLY satisfiable -- the
#: EMPTY drawing satisfies symmetry and tiling, so a solver
#: that drew nothing scored 2/2 held-out. Equal division is
#: the non-vacuous anchor here: the empty drawing fails it
#: (measured: empty verdict 0.0 on all 8 sweep candidates),
#: so doing nothing scores 0 held-out, as it does issued.
HELD_OUT_FAMILY_SPEC: Dict[str, Any] = {
    "width": 5,
    "height": 5,
    "shape_kind": "rectangle_solid",
    "rule_kinds": ("tiling", "equal_division"),
    "n_rules": 2,
    "symbol_mode": "constrained",
    "colors": ("green", "yellow"),
    "symbols": ("#", "+"),
}


#: A task's schema: (shape family, rule kinds, symbol
#: alphabet, colour alphabet). Rule kinds / alphabets are
#: frozensets: disjointness is about the SETS, not their order.
TaskSchema = Tuple[str, frozenset, frozenset, frozenset]


def task_schema(task: Any) -> TaskSchema:
    """The schema of ``task``: its shape family, the set of its
    rule kinds, its symbol alphabet, its colour alphabet."""
    return (
        str(task.shape_kind),
        frozenset(r.kind for r in task.rules),
        frozenset(task.allowed_symbols),
        frozenset(task.allowed_colors),
    )


def schemas_disjoint(a: TaskSchema, b: TaskSchema) -> bool:
    """True iff two schemas are disjoint: different shape
    families, disjoint rule-kind sets, disjoint symbol
    alphabets, disjoint colour alphabets. A solver that
    memorized schema ``a`` has nothing to transfer to a task
    of schema ``b``: no shape, no rule kind, no label matches."""
    return (
        a[0] != b[0]
        and not (a[1] & b[1])
        and not (a[2] & b[2])
        and not (a[3] & b[3])
    )


def families_schema_disjoint(issued: Any, held_out: Any) -> bool:
    """True iff EVERY issued/held-out pair is schema-disjoint.
    Checked on the actual tasks, never on the request that
    built them. Vacuously True when either family is empty."""
    issued_schemas = [task_schema(t) for t in issued]
    held_schemas = [task_schema(t) for t in held_out]
    return all(
        schemas_disjoint(a, b)
        for a in issued_schemas for b in held_schemas
    )


# ---------------------------------------------------------------------------
# Building a schema-disjoint pair of families
# ---------------------------------------------------------------------------


def _family_schema(spec: Dict[str, Any]) -> TaskSchema:
    """The schema a generation specification AIMS at (shape,
    requested rule kinds, requested alphabets). Candidates are
    checked against this AND against the actual other family."""
    return (
        str(spec["shape_kind"]),
        frozenset(spec["rule_kinds"]),
        frozenset(spec["symbols"]),
        frozenset(spec["colors"]),
    )


def build_held_out_pair(
        n_issued: int = 2,
        n_held_out: int = 2,
        seed: Optional[int] = None,
        max_attempts: int = 40,
        unique_loop: bool = False,
        issued_spec: Optional[Dict[str, Any]] = None,
        held_out_spec: Optional[Dict[str, Any]] = None,
        ) -> Tuple[List[Any], List[Any]]:
    """Build a schema-disjoint (issued, held-out) pair of task
    families: ``n_issued`` tasks from ``issued_spec`` (default
    ``ISSUED_FAMILY_SPEC``) and ``n_held_out`` from
    ``held_out_spec`` (default ``HELD_OUT_FAMILY_SPEC``).
    Per-family seeds derive from ``seed`` (``None`` = fresh
    random seeds), so an explicit seed reproduces the same
    pair -- up to the generator's own determinism (see the
    Round 5 build notes: ``generate_task`` with a fixed seed
    was observed to vary across processes, 18 vs 19 rules on
    seed 317, so a pair is reproducible only as far as the
    generator is).

    Every candidate is CHECKED for schema-disjointness
    against the other family's schema before acceptance: an
    issued candidate must be disjoint from the held-out
    specification's schema, and a held-out candidate must be
    disjoint from EVERY accepted issued task's actual schema.
    A failing candidate is discarded and the next seed tried.
    Raises RuntimeError if either family cannot be filled
    within ``max_attempts`` candidates -- a failed build,
    never a silently non-disjoint family. Raises ValueError
    for non-positive family sizes, for UNEQUAL family sizes
    (Round 7, §R30: the Lean biconditional hH+hX ⟺ hcover
    needs equal lengths -- the premise ``hlen`` -- so the
    builder enforces it instead of letting an unequal pair
    through; raising, not padding, because padding would
    fabricate tasks). A rule-free candidate is DISCARDED, not
    accepted (Round 7, §R30: a task with no rules has empty
    schema and is "disjoint" with everything -- degenerate --
    so it never enters either family).

    ``unique_loop`` defaults to False: with the uniqueness
    loop on, its discriminators range over all rule kinds and
    no disjoint pair was achievable in the measured sweep
    (see the module docstring). Pass True only to measure
    that failure honestly.
    """
    if n_issued < 1 or n_held_out < 1:
        raise ValueError(
            f"families must be non-empty: n_issued={n_issued}, "
            f"n_held_out={n_held_out}")
    if n_issued != n_held_out:
        raise ValueError(
            f"families must have equal lengths (Round 7, §R30: "
            f"the Lean biconditional needs hlen): "
            f"n_issued={n_issued}, n_held_out={n_held_out}")
    issued_spec = dict(ISSUED_FAMILY_SPEC
                       if issued_spec is None else issued_spec)
    held_out_spec = dict(HELD_OUT_FAMILY_SPEC
                         if held_out_spec is None else held_out_spec)
    rng = random.Random(seed)
    held_spec_schema = _family_schema(held_out_spec)

    issued: List[Any] = []
    attempts = 0
    while len(issued) < n_issued:
        attempts += 1
        if attempts > max_attempts:
            raise RuntimeError(
                f"could not build {n_issued} issued tasks "
                f"schema-disjoint from the held-out specification "
                f"within {max_attempts} attempts "
                f"(got {len(issued)}); the generator's repair rules "
                f"may be leaking held-out schema components")
        candidate = generate_task(
            seed=rng.randrange(2 ** 31), unique_loop=unique_loop,
            **issued_spec)
        if not candidate.rules:
            # Rule-free task: empty schema, "disjoint" with
            # everything -- degenerate, never accepted (§R30).
            continue
        if schemas_disjoint(task_schema(candidate), held_spec_schema):
            issued.append(candidate)

    held_out: List[Any] = []
    attempts = 0
    while len(held_out) < n_held_out:
        attempts += 1
        if attempts > max_attempts:
            raise RuntimeError(
                f"could not build {n_held_out} held-out tasks "
                f"schema-disjoint from the issued family within "
                f"{max_attempts} attempts (got {len(held_out)}); "
                f"the generator's repair rules may be leaking "
                f"issued schema components")
        candidate = generate_task(
            seed=rng.randrange(2 ** 31), unique_loop=unique_loop,
            **held_out_spec)
        if not candidate.rules:
            # Rule-free task: empty schema, "disjoint" with
            # everything -- degenerate, never accepted (§R30).
            continue
        if all(schemas_disjoint(task_schema(candidate),
                                task_schema(t)) for t in issued):
            held_out.append(candidate)
    return issued, held_out


# ---------------------------------------------------------------------------
# Measuring a solver on both families: premise X as a number
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class HeldOutMeasurement:
    """A solver's measured held-out performance.

    ``issued_total`` / ``held_out_total`` are the solver's
    verdict-sums (binary verdict 1.0 = solved) over the two
    families -- Lean ``acFamScore σ F`` and ``acMeasuredL``.
    ``measured_spec`` is issued minus held-out (Lean
    ``acMeasuredSpec``). ``audit_gain_total`` is the sum of
    the per-task audit gains over the issued family -- the
    threshold g for X, in family-total units. ``x_holds`` is
    premise X as a measured Boolean: ``0 <= spec <= g``.
    ``schema_disjoint`` is whether the two families actually
    measured were schema-disjoint. ``errors`` records every
    solver failure (task id + exception) that scored 0.0;
    empty means the solver ran clean on every task.
    """

    issued_total: float
    held_out_total: float
    measured_spec: float
    audit_gain_total: float
    x_holds: bool
    schema_disjoint: bool
    issued_n: int
    held_out_n: int
    issued_scores: Tuple[float, ...]
    held_out_scores: Tuple[float, ...]
    errors: Tuple[str, ...]

    def to_dict(self) -> Dict[str, Any]:
        return {
            "issued_total": self.issued_total,
            "held_out_total": self.held_out_total,
            "measured_spec": self.measured_spec,
            "audit_gain_total": self.audit_gain_total,
            "x_holds": self.x_holds,
            "schema_disjoint": self.schema_disjoint,
            "issued_n": self.issued_n,
            "held_out_n": self.held_out_n,
            "issued_scores": list(self.issued_scores),
            "held_out_scores": list(self.held_out_scores),
            "errors": list(self.errors),
        }


def measure_held_out(
        solver: Callable[[Any], Drawing],
        issued: Any,
        held_out: Any) -> HeldOutMeasurement:
    """Run ``solver`` (``task -> Drawing``) on the issued and
    held-out families and measure premise X. Each drawing is
    scored with the ONE verifier (``verify_drawing``, binary
    verdict); the audit gain total is ``family_audit_gain`` over
    the issued family (the single aggregation definition -- sum
    of the per-task gains; see ``engine/shortcut_audit.py``). A
    solver failure on a task is recorded in ``errors`` and scores
    0.0 there -- never faked, never silently dropped. Raises
    ValueError for an empty family (a total over no tasks is not
    a measurement), for UNEQUAL family lengths (Round 7, §R30:
    the Lean biconditional hH+hX ⟺ hcover needs equal lengths
    -- the premise ``hlen`` -- so a run with unequal families is
    refused, not measured), and for any RULE-FREE task in
    either family (Round 7, §R30: a task with no rules has empty
    schema and is "disjoint" with everything -- degenerate, so
    it never enters a run)."""
    issued = list(issued)
    held_out = list(held_out)
    if not issued or not held_out:
        raise ValueError(
            "held-out measurement needs non-empty families: "
            f"issued={len(issued)}, held_out={len(held_out)}")
    if len(issued) != len(held_out):
        raise ValueError(
            "held-out measurement needs equal-length families "
            "(Round 7, §R30: the Lean biconditional needs hlen): "
            f"issued={len(issued)}, held_out={len(held_out)}")
    if any(not t.rules for t in issued + held_out):
        raise ValueError(
            "held-out measurement rejects rule-free tasks "
            "(Round 7, §R30: a task with no rules has empty "
            "schema and is 'disjoint' with everything)")

    def _run(tasks: Any) -> Tuple[List[float], List[str]]:
        scores: List[float] = []
        errors: List[str] = []
        for task in tasks:
            try:
                drawing = solver(task)
                scores.append(float(verify_drawing(task, drawing).verdict))
            except Exception as exc:  # noqa: BLE001 - recorded, not hidden
                errors.append(f"{task.task_id}: {type(exc).__name__}: {exc}")
                scores.append(0.0)
        return scores, errors

    issued_scores, issued_errors = _run(issued)
    held_scores, held_errors = _run(held_out)
    issued_total = float(sum(issued_scores))
    held_total = float(sum(held_scores))
    spec = issued_total - held_total
    # THE family aggregation (Round 6, single definition):
    # family_audit_gain sums the per-task gains; this module
    # computes no aggregation of its own.
    gain_total = family_audit_gain(issued)
    return HeldOutMeasurement(
        issued_total=issued_total,
        held_out_total=held_total,
        measured_spec=spec,
        audit_gain_total=gain_total,
        x_holds=(0.0 <= spec <= gain_total),
        schema_disjoint=families_schema_disjoint(issued, held_out),
        issued_n=len(issued),
        held_out_n=len(held_out),
        issued_scores=tuple(issued_scores),
        held_out_scores=tuple(held_scores),
        errors=tuple(issued_errors + held_errors),
    )


def measure_held_out_pair(
        solver: Callable[[Any], Drawing],
        n_issued: int = 2,
        n_held_out: int = 2,
        seed: Optional[int] = None,
        max_attempts: int = 40,
        unique_loop: bool = False) -> Tuple[HeldOutMeasurement,
                                            List[Any], List[Any]]:
    """Build a schema-disjoint pair (``build_held_out_pair``)
    and measure ``solver`` on it (``measure_held_out``).
    Returns (measurement, issued, held_out)."""
    issued, held_out = build_held_out_pair(
        n_issued=n_issued, n_held_out=n_held_out, seed=seed,
        max_attempts=max_attempts, unique_loop=unique_loop)
    return measure_held_out(solver, issued, held_out), issued, held_out


# ---------------------------------------------------------------------------
# Repeated exams: fluctuation as a MEASURED number (Round 7)
# ---------------------------------------------------------------------------
#
# Mohamed's idea (2026-12-09): general intelligence can be
# measured with SEVERAL exams plus measuring FLUCTUATION -- if
# fluctuation is stable (low) with high performance, it is NOT
# luck, it is pure intelligence. Lean proves the RANDOM half
# (``lean/Fluctuation.lean``: ``fl_luck_needs_exams``,
# ``fl_mean_luck_bound``) conditional on the named empirical
# premise ``hInd`` -- the realized luck list obeys the
# independence scaling, squared mean luck shrinking like
# σ²/n. The Round 6 engine measured NO fluctuation at all, so
# the bound stayed a Lean-only conditional. This section is the
# engine side: run n fresh held-out exams and record the
# per-exam numbers the Lean bound needs.
#
# What the Lean definitions need, and what this returns:
# * ``flMean e`` -- the sample mean of the per-exam held-out
#   totals (``mean_held_out``);
# * ``flVar e`` -- the POPULATION variance, mean squared
#   deviation from the mean (``variance_held_out``);
# * ``flMeanVar σ n = σ²/n`` -- the variance of the sample
#   mean; its square root is the standard error, which falls
#   like 1/√n (``std_error_held_out``), with σ² taken as the
#   MEASURED per-exam variance;
# * ``flLuckBound σ n δ = σ²/(n·δ²)`` -- the Chebyshev luck
#   bound (``luck_bound``), again with σ² = the measured
#   per-exam variance and δ the deviation threshold in
#   held-out-total units (parameter ``delta``). It falls like
#   1/n (``fl_luck_bound_anti_n`` / ``fl_luck_bound_times``).
#
# n = 1 degenerates HONESTLY: the variance of a single value
# is 0, but the standard error and the luck bound are None and
# ``fluctuation_measured`` is False -- a single exam cannot
# measure fluctuation, and the function never presents it as
# one. A luck bound of 0.0 from one exam would claim zero luck;
# None says the measurement does not exist.
#
# hInd stays empirical, but it is CHECKABLE from the output:
# every exam records the fresh seed it used and whether its
# families were schema-disjoint, so a reader can verify the
# freshness + disjointness the independence claim rests on.
# MEANING RESTATED (Round 8 -- red R37n/R37o): ``luck_bound``
# is a VARIANCE statistic, not a measured luck bound. The
# engine has no luck list, so it cannot discharge ``hInd``
# (Lean ``Fluctuation.lean``: the realized luck list obeys
# the independence scaling), and no Lean interface theorem
# connects this output to ``fl_mean_luck_bound``. A constant
# scorer has σ² = 0 and the bound reads 0.0, while ``hInd``
# is FALSE for a constant-100 scorer (R37n) -- a zero bound
# states zero variance, not zero luck. The bound becomes a
# luck bound ONLY under the named premise ``hInd``; the field
# name and units are kept exactly as the Lean mapping needs
# them (n, per-exam totals, delta in held-out-total units),
# so a future interface theorem plugs into this output
# unchanged. The honest limit stands and is stated, not hidden: stability
# rules out LUCK, not systematic narrow skill -- a run with
# zero fluctuation and a high score is precision, not accuracy
# (Lean ``fl_stable_wrong_r18b``: nine exams, all 100, L = 0).


def repeated_exam_stats(
        totals: Any,
        delta: float = 1.0) -> Dict[str, Any]:
    """Pure statistics of a list of per-exam held-out totals --
    the numbers ``lean/Fluctuation.lean`` needs, computed from
    measured values only.

    Returns ``n`` (exam count), ``mean`` (Lean ``flMean``),
    ``variance`` (Lean ``flVar``: population variance, mean
    squared deviation from the mean), ``std_error`` (√(σ²/n),
    the 1/√n scaling, with σ² = the measured variance) and
    ``luck_bound`` (Lean ``flLuckBound``: σ²/(n·δ²), the
    Chebyshev bound on the mean's deviation by ``delta``).
    ``delta`` must be positive (it is a deviation threshold in
    held-out-total units). With fewer than 2 exams there is no
    fluctuation to measure: ``std_error`` and ``luck_bound``
    are None (the variance is still honestly 0.0 for n = 1).
    Raises ValueError for an empty list or a non-positive
    ``delta``. No unmeasured bound is ever presented as
    measured: the dict carries ``n`` and the per-exam values
    are the caller's to keep.
    MEANING (Round 8, R37n/R37o): ``luck_bound`` is a VARIANCE
    statistic -- the Chebyshev formula evaluated at σ² = the
    measured per-exam variance -- not a measured luck bound.
    The engine has no luck list and does not discharge ``hInd``;
    a constant input (variance 0) yields a bound of 0.0, which
    states zero dispersion, not zero luck."""
    values = [float(v) for v in totals]
    n = len(values)
    if n == 0:
        raise ValueError(
            "repeated-exam statistics need at least one exam")
    if not delta > 0:
        raise ValueError(
            f"luck-bound deviation threshold must be positive: "
            f"delta={delta}")
    mean = sum(values) / n
    variance = sum((v - mean) ** 2 for v in values) / n
    if n < 2:
        std_error = None
        luck_bound = None
    else:
        std_error = math.sqrt(variance / n)
        luck_bound = variance / (n * delta ** 2)
    return {
        "n": n,
        "mean": mean,
        "variance": variance,
        "std_error": std_error,
        "luck_bound": luck_bound,
    }


@dataclass(frozen=True)
class RepeatedHeldOutMeasurement:
    """A solver's measured held-out performance over n fresh
    exams (Mohamed's repeated-exam + fluctuation measurement).

    ``n`` is the exam count and ``seeds`` the fresh seed used
    for each exam (distinct 31-bit seeds, so each exam's
    family pair comes from its own seed stream); ``exams`` is
    the per-exam ``HeldOutMeasurement`` (each records its own
    ``schema_disjoint`` -- the freshness + disjointness the
    independence premise ``hInd`` rests on is checkable per
    exam). ``held_out_totals`` / ``issued_totals`` are the
    per-exam totals in exam order. ``mean_held_out`` is the
    sample mean of the held-out totals (Lean ``flMean``);
    ``variance_held_out`` is their population variance (Lean
    ``flVar``). ``std_error_held_out`` is √(σ²/n) with σ² =
    the measured variance -- the 1/√n scaling (Lean
    ``flMeanVar``); ``luck_bound`` is the Chebyshev luck bound
    σ²/(n·δ²) at deviation ``delta`` (Lean ``flLuckBound``) --
    a VARIANCE statistic, not a measured luck bound (Round 8,
    R37n/R37o: the engine has no luck list and does not
    discharge ``hInd``; a zero bound from a constant scorer
    states zero variance, not zero luck).
    ``fluctuation_measured`` is False for n = 1: a single exam
    cannot measure fluctuation, so ``std_error_held_out`` and
    ``luck_bound`` are None there and the result must not be
    presented as a fluctuation measurement.
    """

    n: int
    seeds: Tuple[int, ...]
    exams: Tuple[HeldOutMeasurement, ...]
    held_out_totals: Tuple[float, ...]
    issued_totals: Tuple[float, ...]
    mean_held_out: float
    variance_held_out: float
    std_error_held_out: Optional[float]
    delta: float
    luck_bound: Optional[float]
    fluctuation_measured: bool

    def to_dict(self) -> Dict[str, Any]:
        return {
            "n": self.n,
            "seeds": list(self.seeds),
            "exams": [e.to_dict() for e in self.exams],
            "held_out_totals": list(self.held_out_totals),
            "issued_totals": list(self.issued_totals),
            "mean_held_out": self.mean_held_out,
            "variance_held_out": self.variance_held_out,
            "std_error_held_out": self.std_error_held_out,
            "delta": self.delta,
            "luck_bound": self.luck_bound,
            "fluctuation_measured": self.fluctuation_measured,
        }


def measure_held_out_repeated(
        solver: Callable[[Any], Drawing],
        n: int = 5,
        n_issued: int = 2,
        n_held_out: int = 2,
        seed: Optional[int] = None,
        delta: float = 1.0,
        max_attempts: int = 40,
        unique_loop: bool = False) -> RepeatedHeldOutMeasurement:
    """Run ``solver`` on n FRESH held-out exams and measure
    fluctuation. Each exam builds its own schema-disjoint
    family pair (``build_held_out_pair``) from its own fresh
    seed and measures the solver on it (``measure_held_out``);
    the exam seeds are distinct draws from one seeded stream
    (``seed=None`` = fresh random seeds), so each exam's pair
    comes from a disjoint seed range and the per-exam
    independence claim is checkable from the returned seeds.
    An explicit ``seed`` reproduces the same exams. Returns
    the per-exam measurements plus the sample mean, population
    variance, standard error (1/√n) and Chebyshev luck bound
    of the held-out totals -- see ``repeated_exam_stats`` and
    the section header. Raises ValueError for n < 1 or a
    non-positive ``delta``. With n = 1 the result is honestly
    NOT a fluctuation measurement (``fluctuation_measured``
    False, standard error and luck bound None). MEANING
    (Round 8, R37n/R37o): ``luck_bound`` is a VARIANCE
    statistic, not a measured luck bound -- the engine has no
    luck list and does not discharge ``hInd``; a zero bound
    from a constant scorer states zero variance, not zero
    luck. Field names and units are exactly what a future Lean
    interface theorem's premises need (n, per-exam totals,
    delta in held-out-total units)."""
    if n < 1:
        raise ValueError(
            f"repeated exams need at least one exam: n={n}")
    if not delta > 0:
        raise ValueError(
            f"luck-bound deviation threshold must be positive: "
            f"delta={delta}")
    rng = random.Random(seed)
    seeds: List[int] = []
    seen = set()
    while len(seeds) < n:
        candidate = rng.randrange(2 ** 31)
        if candidate not in seen:
            seen.add(candidate)
            seeds.append(candidate)
    exams: List[HeldOutMeasurement] = []
    for exam_seed in seeds:
        issued, held_out = build_held_out_pair(
            n_issued=n_issued, n_held_out=n_held_out,
            seed=exam_seed, max_attempts=max_attempts,
            unique_loop=unique_loop)
        exams.append(measure_held_out(solver, issued, held_out))
    held_totals = tuple(e.held_out_total for e in exams)
    issued_totals = tuple(e.issued_total for e in exams)
    stats = repeated_exam_stats(held_totals, delta=delta)
    return RepeatedHeldOutMeasurement(
        n=n,
        seeds=tuple(seeds),
        exams=tuple(exams),
        held_out_totals=held_totals,
        issued_totals=issued_totals,
        mean_held_out=stats["mean"],
        variance_held_out=stats["variance"],
        std_error_held_out=stats["std_error"],
        delta=delta,
        luck_bound=stats["luck_bound"],
        fluctuation_measured=(n >= 2),
    )
