#!/usr/bin/env python3
"""Incident-memory protocol gate for Mizan.

Mohamed's rule (2026-12-20): review old conversation/incident records,
extract what prevents falling into the same error twice, and program the
protocol so forgetting is hard.  "Reviewed" is not a result.

This module makes that rule machine-checkable:

* ``docs/INCIDENT_REGISTRY.json`` is the canonical incident memory.
  Every incident names what happened, the root cause, trigger patterns
  (file globs and/or claim types), controls, residual risk and the
  completion rule.  Every incident must carry at least one
  machine-checkable control (automated gate or regression test); a
  checklist alone is not a programmed prevention.
* A work/evidence packet must carry ``incident_review``: the registry
  hash it was reviewed against, owner and a *different* independent
  verifier, claim types, file patterns, every relevant incident
  reviewed, and a passing check with an evidence path for *every*
  control of every relevant incident.
* Relevance is inferred, not self-selected: an incident is relevant
  when a trigger glob matches a declared file pattern or a trigger
  equals a declared claim type.  Omitting a relevant incident, a
  control, or the independent verifier rejects the packet.
* Completion scope is checked against denominators: a whole-project
  or published claim requires checked == total; a measurement claim
  requires denominator, settings and separated provider errors.

The gate cannot prove judgement inside free-text fields.  It forces
the fields, the denominator, the independent verifier and the control
evidence to exist before completion may be claimed.
"""

from __future__ import annotations

import argparse
import fnmatch
import hashlib
import json
import sys
from pathlib import Path

REGISTRY_REL = "docs/INCIDENT_REGISTRY.json"
CONTROL_KINDS = {"automated_gate", "regression_test", "checklist",
                 "independent_review"}
MACHINE_KINDS = {"automated_gate", "regression_test"}
CLAIM_TYPES = {"measurement", "prompt", "scoring", "docs", "publish",
               "claim", "proof", "code"}


class ProtocolError(ValueError):
    """The incident registry or review packet violates the protocol."""


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ProtocolError(message)


def _text(value: object, what: str) -> str:
    _require(isinstance(value, str) and bool(value.strip()),
             f"{what} must be a non-empty string")
    return value.strip()


def _list(value: object, what: str) -> list:
    _require(isinstance(value, list), f"{what} must be a list")
    return value


def registry_sha256(registry_bytes: bytes) -> str:
    return hashlib.sha256(registry_bytes).hexdigest()


def validate_registry(registry: object,
                      contents: dict[str, bytes] | None = None) -> dict:
    """Validate registry structure; optionally that evidence paths exist."""
    _require(isinstance(registry, dict), "incident registry must be an object")
    _require(registry.get("schema_version") == 1,
             "incident registry schema_version must be 1")
    _text(registry.get("purpose"), "registry purpose")
    incidents = _list(registry.get("incidents"), "registry incidents")
    _require(bool(incidents), "incident registry must not be empty")
    seen: set[str] = set()
    control_total = 0
    for index, incident in enumerate(incidents):
        where = f"incidents[{index}]"
        _require(isinstance(incident, dict), f"{where} must be an object")
        incident_id = _text(incident.get("id"), f"{where}.id")
        _require(incident_id not in seen,
                 f"duplicate incident id {incident_id!r}")
        seen.add(incident_id)
        for field in ("date", "title", "source", "what_happened",
                      "root_cause", "residual_risk", "completion_rule"):
            _text(incident.get(field), f"incident {incident_id}.{field}")
        triggers = _list(incident.get("triggers"),
                         f"incident {incident_id}.triggers")
        _require(bool(triggers),
                 f"incident {incident_id} needs at least one trigger")
        for trigger in triggers:
            _text(trigger, f"incident {incident_id} trigger")
        controls = _list(incident.get("controls"),
                         f"incident {incident_id}.controls")
        _require(bool(controls),
                 f"incident {incident_id} needs at least one control")
        control_ids: set[str] = set()
        machine = 0
        for control in controls:
            _require(isinstance(control, dict),
                     f"incident {incident_id} control must be an object")
            control_id = _text(control.get("id"),
                               f"incident {incident_id} control id")
            _require(control_id not in control_ids,
                     f"incident {incident_id} duplicate control {control_id!r}")
            control_ids.add(control_id)
            kind = control.get("kind")
            _require(kind in CONTROL_KINDS,
                     f"incident {incident_id} control {control_id}: kind "
                     f"must be one of {sorted(CONTROL_KINDS)}")
            if kind in MACHINE_KINDS:
                machine += 1
            _text(control.get("description"),
                  f"incident {incident_id} control {control_id} description")
            paths = _list(control.get("evidence_paths"),
                          f"incident {incident_id} control {control_id} "
                          "evidence_paths")
            _require(bool(paths),
                     f"incident {incident_id} control {control_id} needs "
                     "evidence_paths; an unevidenced control is a wish")
            for path in paths:
                path = _text(path, f"incident {incident_id} evidence path")
                if contents is not None:
                    _require(path in contents,
                             f"incident {incident_id} control {control_id}: "
                             f"evidence path {path!r} is not in the manifest")
            control_total += 1
        _require(machine > 0,
                 f"incident {incident_id} has no machine-checkable control "
                 "(automated_gate or regression_test); checklist-only "
                 "prevention is exactly how the error repeats")
    return {"incidents": len(incidents), "controls": control_total,
            "incident_ids": sorted(seen)}


def relevant_incidents(registry: dict, file_patterns: list[str],
                       claim_types: list[str]) -> list[dict]:
    """Incidents triggered by declared file patterns or claim types.

    A trigger matches when it equals a claim type, or when the trigger
    glob and a declared file pattern can name a common file.  Pattern
    overlap is approximated conservatively: literal equality, either
    pattern matching the other's literal prefix, or a shared directory
    prefix.  Conservative over-inclusion is intended: reviewing one
    extra incident is cheap; forgetting the relevant one is the
    incident this protocol exists to prevent.
    """
    relevant = []
    for incident in registry["incidents"]:
        hit = False
        for trigger in incident["triggers"]:
            if trigger in claim_types:
                hit = True
                break
            for pattern in file_patterns:
                if _patterns_overlap(trigger, pattern):
                    hit = True
                    break
            if hit:
                break
        if hit:
            relevant.append(incident)
    return relevant


def _literal_prefix(pattern: str) -> str:
    cut = len(pattern)
    for char in "*?[":
        pos = pattern.find(char)
        if pos != -1:
            cut = min(cut, pos)
    return pattern[:cut]


def _patterns_overlap(a: str, b: str) -> bool:
    if a == b:
        return True
    if fnmatch.fnmatchcase(_literal_prefix(a), b) and _literal_prefix(a):
        return True
    if fnmatch.fnmatchcase(_literal_prefix(b), a) and _literal_prefix(b):
        return True
    pa, pb = _literal_prefix(a), _literal_prefix(b)
    if pa and pb and (pa.startswith(pb) or pb.startswith(pa)):
        return True
    # Same top directory with globs on both sides can overlap.
    top_a = a.split("/", 1)[0]
    top_b = b.split("/", 1)[0]
    if top_a == top_b and ("*" in a or "*" in b) and "/" in a and "/" in b:
        return True
    return False


def validate_incident_review(review: object, registry: dict,
                             registry_bytes: bytes,
                             contents: dict[str, bytes]) -> dict:
    """Validate a packet's incident_review against the frozen registry."""
    _require(isinstance(review, dict),
             "incident_review is required: name the incidents reviewed, "
             "the controls checked and the independent verifier; "
             "'reviewed' without them is not a result")
    _require(review.get("registry_path", REGISTRY_REL) == REGISTRY_REL,
             f"incident_review.registry_path must be {REGISTRY_REL}")
    _require(review.get("registry_sha256") == registry_sha256(registry_bytes),
             "incident_review.registry_sha256 does not match the frozen "
             "registry; the review was done against a different incident "
             "memory and must be redone")
    owner = _text(review.get("owner"), "incident_review.owner")
    verifier = _text(review.get("independent_verifier"),
                     "incident_review.independent_verifier")
    _require(owner != verifier,
             "independent_verifier must differ from owner; a worker's own "
             "claim is not evidence")
    claim_types = [_text(t, "incident_review.claim_types entry")
                   for t in _list(review.get("claim_types"),
                                  "incident_review.claim_types")]
    _require(bool(claim_types), "incident_review.claim_types must not be empty")
    unknown = [t for t in claim_types if t not in CLAIM_TYPES]
    _require(not unknown,
             f"unknown claim_types {unknown}; use {sorted(CLAIM_TYPES)}")
    file_patterns = [_text(p, "incident_review.file_patterns entry")
                     for p in _list(review.get("file_patterns"),
                                    "incident_review.file_patterns")]
    _require(bool(file_patterns),
             "incident_review.file_patterns must not be empty")
    for pattern in file_patterns:
        _require(pattern not in {"*", "**", "**/*"},
                 "incident_review.file_patterns must name files")

    relevant = relevant_incidents(registry, file_patterns, claim_types)
    relevant_ids = [i["id"] for i in relevant]
    reviewed = [_text(i, "incident_review.reviewed_incident_ids entry")
                for i in _list(review.get("reviewed_incident_ids"),
                               "incident_review.reviewed_incident_ids")]
    missing = [i for i in relevant_ids if i not in reviewed]
    _require(not missing,
             "relevant incidents not reviewed: " + ", ".join(missing) +
             "; relevance is inferred from file patterns and claim "
             "types, not self-selected")

    checks = _list(review.get("checks"), "incident_review.checks")
    by_key: dict[tuple[str, str], dict] = {}
    for check in checks:
        _require(isinstance(check, dict), "incident check must be an object")
        key = (_text(check.get("incident_id"), "check.incident_id"),
               _text(check.get("control_id"), "check.control_id"))
        _require(key not in by_key, f"duplicate incident check {key}")
        _require(check.get("result") == "pass",
                 f"incident check {key} result must be 'pass'; a failed "
                 "or unrun control blocks completion, it is not waived")
        evidence = _text(check.get("evidence_path"),
                         f"incident check {key} evidence_path")
        _require(evidence in contents,
                 f"incident check {key}: evidence_path {evidence!r} is "
                 "not in the frozen manifest")
        _text(check.get("detail"), f"incident check {key} detail")
        by_key[key] = check
    unchecked = []
    for incident in relevant:
        for control in incident["controls"]:
            if (incident["id"], control["id"]) not in by_key:
                unchecked.append(f"{incident['id']}/{control['id']}")
    _require(not unchecked,
             "relevant incident controls without a passing evidenced "
             "check: " + ", ".join(unchecked))

    completion = review.get("completion_claim")
    _require(isinstance(completion, dict),
             "incident_review.completion_claim is required: state the "
             "scope actually checked, with denominators")
    _text(completion.get("text"), "completion_claim.text")
    scope = completion.get("scope")
    _require(scope in {"checked_subset", "whole_project", "published"},
             "completion_claim.scope must be checked_subset, "
             "whole_project or published")
    checked = completion.get("checked_files")
    total = completion.get("total_files")
    _require(isinstance(checked, int) and isinstance(total, int)
             and 0 < checked <= total,
             "completion_claim needs 0 < checked_files <= total_files")
    if scope in {"whole_project", "published"}:
        _require(checked == total,
                 f"scope {scope} requires checked_files == total_files "
                 f"({checked} != {total}); subset review must be "
                 "claimed as checked_subset with its denominator")
    if scope == "published":
        _text(completion.get("readback_commit"),
              "completion_claim.readback_commit")
        _require(completion.get("ci_conclusion") == "success",
                 "published scope requires ci_conclusion success on the "
                 "readback commit")
    _require(isinstance(completion.get("failures"), int)
             and completion["failures"] >= 0,
             "completion_claim.failures must be a non-negative int; "
             "succeeded/failed/total is the required form")
    _text(completion.get("limits"), "completion_claim.limits")
    activity = completion.get("activity")
    _require(isinstance(activity, dict),
             "completion_claim.activity is required: dispatched, "
             "running, waiting, finished and blocked are different "
             "states and silence is not progress")
    _require(activity.get("state") in
             {"running", "waiting", "finished", "blocked"},
             "completion_claim.activity.state must be running, "
             "waiting, finished or blocked")
    _text(activity.get("last_activity"),
          "completion_claim.activity.last_activity")
    if activity["state"] == "blocked":
        _text(activity.get("blocked_reason"),
              "completion_claim.activity.blocked_reason")
    if "claim" in claim_types:
        kill = completion.get("kill_criteria")
        _require(isinstance(kill, dict),
                 "claim completion requires kill_criteria with "
                 "tested, killed and untested clauses")
        for field in ("tested", "killed", "untested"):
            _list(kill.get(field), f"kill_criteria.{field}")
    if "measurement" in claim_types:
        _text(completion.get("denominator"),
              "completion_claim.denominator (measurement)")
        _text(completion.get("settings"),
              "completion_claim.settings (measurement)")
        _require(completion.get("provider_errors_separate") is True,
                 "measurement completion requires "
                 "provider_errors_separate: true")
        _require(completion.get("settings_verified") is True,
                 "measurement completion requires settings_verified: "
                 "model, effort, temperature, limits and relay "
                 "conditions checked before scored calls")
        _require(completion.get("same_tasks_and_seeds") is True,
                 "measurement completion requires "
                 "same_tasks_and_seeds: true")
        _require(completion.get("stratified_order") is True,
                 "measurement completion requires stratified_order: "
                 "true so a quota stop stays comparable")
        _text(completion.get("contamination_status"),
              "completion_claim.contamination_status (measurement); "
              "in-agent rows must carry their label")
    return {
        "relevant_incident_ids": relevant_ids,
        "checks": len(by_key),
        "owner": owner,
        "independent_verifier": verifier,
        "claim_types": claim_types,
        "file_patterns": file_patterns,
        "completion_scope": scope,
    }


def load_registry(contents: dict[str, bytes]) -> tuple[dict, bytes]:
    _require(REGISTRY_REL in contents,
             f"{REGISTRY_REL} is not in the frozen manifest; incident "
             "memory must publish with the work it governs")
    raw = contents[REGISTRY_REL]
    try:
        registry = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ProtocolError(f"incident registry is not valid JSON: {error}")
    validate_registry(registry, contents)
    return registry, raw


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".",
                        help="repository root containing docs/ and tools/")
    parser.add_argument("--check-registry", action="store_true",
                        help="validate the registry and its evidence paths")
    parser.add_argument("--checklist", action="store_true",
                        help="print required incident controls for the "
                             "declared file patterns and claim types")
    parser.add_argument("--file-pattern", action="append", default=[])
    parser.add_argument("--claim-type", action="append", default=[])
    args = parser.parse_args(argv)
    root = Path(args.root)
    registry_path = root / REGISTRY_REL
    if not registry_path.exists():
        print(f"FAIL: {registry_path} missing", file=sys.stderr)
        return 1
    raw = registry_path.read_bytes()
    registry = json.loads(raw.decode("utf-8"))
    contents = {}
    for incident in registry.get("incidents", []):
        for control in incident.get("controls", []):
            for path in control.get("evidence_paths", []):
                target = root / path
                if target.exists():
                    contents[path] = target.read_bytes()
    try:
        summary = validate_registry(registry, contents)
    except ProtocolError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    print(f"incident registry: {summary['incidents']} incidents, "
          f"{summary['controls']} controls, "
          f"sha256 {registry_sha256(raw)}")
    if args.checklist:
        relevant = relevant_incidents(registry, args.file_pattern,
                                      args.claim_type)
        print(f"relevant incidents: {len(relevant)}")
        for incident in relevant:
            print(f"- {incident['id']}: {incident['title']}")
            for control in incident["controls"]:
                print(f"  [ ] {control['id']} ({control['kind']}): "
                      f"{control['description']}")
            print(f"  completion: {incident['completion_rule']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
