#!/usr/bin/env python3
"""Evidence gate for automatic publication of Mizan improvements.

Mohamed's rule (2026-12-20): when a team finishes an improvement, the
proven/tested improvement is uploaded automatically; assumptions are not
uploaded as if they were results.  Everything is measured by the Lean 4
ruler, with executable tests for executable claims.

This module validates the small JSON evidence packet that must accompany
an automatic upload.  It does not prove anything by itself: the publish
tool still runs the full Rust/test/equivalence/Lean gates on a frozen
snapshot, compares the remote tree file by file, reads the pushed tree
back, and checks CI for the exact pushed commit.  The packet's job is to
make the claim boundary machine-checkable before any write:

* the improvement's basis must be proven, tested, measured, or refuted
  claims -- never an assumption or hypothesis;
* a ``proven`` claim must cite Lean theorems that exist in the frozen
  manifest and have a ``#print axioms`` line, so the full Lean build's
  sorryAx check actually covers them; every premise of a proven claim
  must also appear as a labelled assumption;
* a ``tested``/``measured``/``refuted`` claim must cite executable or
  recorded evidence;
* assumptions and hypotheses must be labelled in named published files,
  with the label text present in those files, and must never be marked
  as claimed proven;
* at least one refutation attempt must be recorded;
* the packet must name file patterns covering every file that differs
  from the remote tree, so an unrelated packet cannot authorise an
  unrelated upload;
* every packet must carry an incident_review against the frozen
  incident registry (``tools/incident_protocol.py``): relevant
  incidents are inferred from file patterns and claim types, every
  control needs a passing evidenced check, the verifier must differ
  from the owner, and completion scope may not exceed the checked
  denominator -- "reviewed" alone never publishes;
* a measured claim must carry a SHA-256 integrity seal
  (``tools/integrity_seal.py``) binding the task battery/seeds, the
  Lean ruler specification, the raw records, and the published
  results section; if any sealed digest differs from the frozen
  manifest, publication is rejected.  The seal is tamper-evident
  only: it proves neither original honesty nor that tasks were
  unseen in training.
"""

from __future__ import annotations

import fnmatch
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import integrity_seal
import incident_protocol

ELIGIBLE_STATUSES = {"proven", "tested", "measured", "refuted"}
UNPROVEN_STATUSES = {"assumption", "hypothesis"}
ALL_STATUSES = ELIGIBLE_STATUSES | UNPROVEN_STATUSES


class EvidenceError(ValueError):
    """The evidence packet does not satisfy the publication gate."""


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise EvidenceError(message)


def _text(value: object, what: str) -> str:
    _require(isinstance(value, str) and bool(value.strip()),
             f"{what} must be a non-empty string")
    return value.strip()


def _list(value: object, what: str) -> list:
    _require(isinstance(value, list), f"{what} must be a list")
    return value


def _manifest_text(contents: dict[str, bytes], rel: str, what: str) -> str:
    _require(rel in contents, f"{what}: {rel!r} is not in the frozen manifest")
    return contents[rel].decode("utf-8", errors="strict")


def _validate_lean_ref(ref: object, contents: dict[str, bytes], claim_id: str) -> None:
    _require(isinstance(ref, dict), f"claim {claim_id}: lean_refs entries must be objects")
    rel = _text(ref.get("file"), f"claim {claim_id}: lean_ref file")
    theorem = _text(ref.get("theorem"), f"claim {claim_id}: lean_ref theorem")
    _require(rel.endswith(".lean"),
             f"claim {claim_id}: lean_ref file {rel!r} is not a Lean file")
    text = _manifest_text(contents, rel, f"claim {claim_id}: lean_ref")
    declaration = re.compile(
        r"^\s*(?:theorem|lemma)\s+" + re.escape(theorem) + r"(?=[\s({\[:])",
        re.MULTILINE,
    )
    _require(declaration.search(text) is not None,
             f"claim {claim_id}: theorem {theorem!r} not declared in {rel}")
    axioms = re.compile(
        r"^\s*#print\s+axioms\s+" + re.escape(theorem) + r"\s*$",
        re.MULTILINE,
    )
    _require(axioms.search(text) is not None,
             f"claim {claim_id}: {theorem!r} in {rel} has no #print axioms line; "
             "the Lean sorryAx gate would not cover it")


def _validate_evidence_ref(ref: object, contents: dict[str, bytes], claim_id: str) -> None:
    _require(isinstance(ref, dict),
             f"claim {claim_id}: evidence_refs entries must be objects")
    path = ref.get("path")
    _require(bool(path),
             f"claim {claim_id}: each evidence_ref must cite a path in the "
             "frozen manifest; a bare command string is a self-report, not "
             "evidence the gate can inspect")
    _manifest_text(contents, _text(path, f"claim {claim_id}: evidence path"),
                   f"claim {claim_id}: evidence_ref")
    _text(ref.get("result"), f"claim {claim_id}: evidence result")


def _validate_labelled(item: dict, contents: dict[str, bytes], what: str) -> None:
    label = _text(item.get("label"), f"{what}: label")
    labelled_in = _list(item.get("labelled_in"), f"{what}: labelled_in")
    _require(bool(labelled_in), f"{what}: labelled_in must not be empty")
    for rel in labelled_in:
        rel = _text(rel, f"{what}: labelled_in path")
        text = _manifest_text(contents, rel, what)
        _require(label in text,
                 f"{what}: label {label!r} not present in {rel}; "
                 "an assumption must be labelled where readers will see it")


def validate_evidence(packet: object, contents: dict[str, bytes]) -> dict:
    """Validate an evidence packet against the frozen manifest contents.

    Returns a small summary dict.  Raises EvidenceError on any violation.
    """
    _require(isinstance(packet, dict), "evidence packet must be a JSON object")
    _require(packet.get("schema_version") == 1,
             "evidence packet schema_version must be 1")
    improvement = _text(packet.get("improvement"), "improvement")

    assumptions = _list(packet.get("assumptions", []), "assumptions")
    assumption_texts = set()
    for index, assumption in enumerate(assumptions):
        _require(isinstance(assumption, dict),
                 f"assumptions[{index}] must be an object")
        text = _text(assumption.get("text"), f"assumptions[{index}]: text")
        _require(assumption.get("claimed_as_proven") is not True,
                 f"assumption {text!r} is marked claimed_as_proven")
        _validate_labelled(assumption, contents, f"assumption {text!r}")
        assumption_texts.add(text)

    claims = _list(packet.get("claims"), "claims")
    _require(bool(claims), "claims must not be empty")
    by_id: dict[str, dict] = {}
    for index, claim in enumerate(claims):
        _require(isinstance(claim, dict), f"claims[{index}] must be an object")
        claim_id = _text(claim.get("id"), f"claims[{index}]: id")
        _require(claim_id not in by_id, f"duplicate claim id {claim_id!r}")
        _text(claim.get("text"), f"claim {claim_id}: text")
        status = claim.get("status")
        _require(status in ALL_STATUSES,
                 f"claim {claim_id}: status must be one of {sorted(ALL_STATUSES)}")
        if status in UNPROVEN_STATUSES:
            _require(claim.get("claimed_as_proven") is not True,
                     f"claim {claim_id}: {status} must not be claimed as proven")
            _validate_labelled(claim, contents, f"claim {claim_id}")
        elif status == "proven":
            lean_refs = _list(claim.get("lean_refs"), f"claim {claim_id}: lean_refs")
            _require(bool(lean_refs),
                     f"claim {claim_id}: proven claims must cite Lean theorems")
            for ref in lean_refs:
                _validate_lean_ref(ref, contents, claim_id)
            premises = _list(claim.get("premises", []), f"claim {claim_id}: premises")
            for premise in premises:
                premise = _text(premise, f"claim {claim_id}: premise")
                _require(premise in assumption_texts,
                         f"claim {claim_id}: premise {premise!r} is not listed "
                         "as a labelled assumption")
        else:  # tested, measured, refuted
            refs = _list(claim.get("evidence_refs"),
                         f"claim {claim_id}: evidence_refs")
            _require(bool(refs),
                     f"claim {claim_id}: {status} claims must cite evidence")
            for ref in refs:
                _validate_evidence_ref(ref, contents, claim_id)
            if status == "measured":
                _text(claim.get("denominator"), f"claim {claim_id}: denominator")
                _text(claim.get("settings"), f"claim {claim_id}: settings")
        by_id[claim_id] = claim

    basis = _list(packet.get("basis_claim_ids"), "basis_claim_ids")
    _require(bool(basis), "basis_claim_ids must not be empty: an automatic "
                           "upload needs a proven/tested basis, not an assumption")
    for claim_id in basis:
        claim_id = _text(claim_id, "basis_claim_ids entry")
        _require(claim_id in by_id, f"basis claim {claim_id!r} is not in claims")
        _require(by_id[claim_id]["status"] in ELIGIBLE_STATUSES,
                 f"basis claim {claim_id!r} has status "
                 f"{by_id[claim_id]['status']!r}; assumptions and hypotheses "
                 "cannot be the basis of an automatic upload")

    refutations = _list(packet.get("refutations_attempted"),
                        "refutations_attempted")
    _require(bool(refutations),
             "refutations_attempted must record at least one attempt")
    for attempt in refutations:
        _text(attempt, "refutations_attempted entry")

    # Semantic/content verification (Mohamed's protocol, 2026-12-20):
    # a local/remote diff match alone never declares a correction
    # complete.  The packet must record the content audit that ran on
    # the frozen manifest and the file patterns it covered.
    verification = packet.get("content_verification")
    _require(isinstance(verification, dict),
             "content_verification is required: record the semantic/"
             "content audit; diff-match alone is not completeness")
    _text(verification.get("method"), "content_verification.method")
    _require(verification.get("blocking_contradictions") == 0,
             "content_verification.blocking_contradictions must be 0")
    _require(isinstance(verification.get("files_scanned"), int)
             and verification["files_scanned"] > 0,
             "content_verification.files_scanned must be a positive int")
    _require(isinstance(verification.get("lines_scanned"), int)
             and verification["lines_scanned"] > 0,
             "content_verification.lines_scanned must be a positive int")
    verified_patterns = _list(verification.get("file_patterns"),
                              "content_verification.file_patterns")
    _require(bool(verified_patterns),
             "content_verification.file_patterns must not be empty")
    for pattern in verified_patterns:
        pattern = _text(pattern, "content_verification.file_patterns entry")
        _require(pattern not in {"*", "**", "**/*"},
                 "content_verification.file_patterns must name files")

    patterns = _list(packet.get("file_patterns"), "file_patterns")
    _require(bool(patterns), "file_patterns must cover the uploaded files")
    clean_patterns = []
    for pattern in patterns:
        pattern = _text(pattern, "file_patterns entry")
        _require(pattern not in {"*", "**", "**/*"},
                 "file_patterns must name the improvement's files, not everything")
        clean_patterns.append(pattern)

    # SHA-256 integrity seal (Mohamed, 2026-12-20): a results table
    # may not publish unless the battery/seeds, Lean ruler, raw
    # records, and published section still hash to the sealed
    # originals.  Measured claims require a seal; any packet that
    # carries one has it verified against the frozen manifest.
    seal_summary = None
    seal_ref = packet.get("integrity_seal")
    has_measured = any(claim.get("status") == "measured"
                       for claim in claims)
    _require(seal_ref is not None or not has_measured,
             "measured claims require an integrity_seal binding the "
             "battery/seeds, Lean ruler, raw records, and published "
             "results by SHA-256")
    if seal_ref is not None:
        _require(isinstance(seal_ref, dict),
                 "integrity_seal must be an object")
        seal_path = _text(seal_ref.get("path"), "integrity_seal.path")
        seal_text = _manifest_text(contents, seal_path, "integrity_seal")
        try:
            seal = json.loads(seal_text)
        except json.JSONDecodeError as error:
            raise EvidenceError(
                f"integrity seal {seal_path} is not valid JSON: {error}")
        previous = None
        previous_path = seal_ref.get("previous_path")
        if previous_path is not None:
            previous_text = _manifest_text(
                contents, _text(previous_path,
                                "integrity_seal.previous_path"),
                "integrity_seal previous")
            previous = json.loads(previous_text)
        try:
            seal_summary = integrity_seal.verify_seal(
                seal, contents, previous_seal=previous)
        except integrity_seal.SealError as error:
            raise EvidenceError(f"integrity seal gate: {error}")
        expected = seal_ref.get("seal_sha256")
        _require(expected == seal_summary["seal_sha256"],
                 "integrity_seal.seal_sha256 in the packet does not "
                 "match the seal file; resealing tampered records "
                 "cannot publish under the original packet")

    # Incident-memory protocol (Mohamed, 2026-12-20): old errors are
    # prevented by programmed controls, not by remembering harder.
    try:
        registry, registry_raw = incident_protocol.load_registry(contents)
        incident_summary = incident_protocol.validate_incident_review(
            packet.get("incident_review"), registry, registry_raw, contents)
    except incident_protocol.ProtocolError as error:
        raise EvidenceError(f"incident protocol gate: {error}")

    return {
        "incident_review": incident_summary,
        "integrity_seal": seal_summary,
        "improvement": improvement,
        "claims": len(claims),
        "basis_claim_ids": list(basis),
        "assumptions": len(assumptions),
        "file_patterns": clean_patterns,
        "verified_patterns": list(verified_patterns),
    }


def validate_changed_coverage(summary: dict, changed: list[str],
                              evidence_rel: str) -> None:
    """Every file that differs from the remote must be covered by the packet."""
    patterns = summary["file_patterns"]
    verified = summary.get("verified_patterns", [])
    incident_patterns = summary.get("incident_review", {}).get(
        "file_patterns", [])
    uncovered = [
        rel for rel in changed
        if rel != evidence_rel
        and not (any(fnmatch.fnmatchcase(rel, pattern) for pattern in patterns)
                 and any(fnmatch.fnmatchcase(rel, pattern)
                         for pattern in verified)
                 and any(fnmatch.fnmatchcase(rel, pattern)
                         for pattern in incident_patterns))
    ]
    _require(not uncovered,
             "evidence/content-verification does not cover changed files: "
             + ", ".join(uncovered[:20])
             + (" ..." if len(uncovered) > 20 else ""))


def load_evidence(source: Path, rel: str, contents: dict[str, bytes]) -> dict:
    """Load and validate the packet at ``rel`` inside the frozen manifest."""
    text = _manifest_text(contents, rel, "evidence packet")
    try:
        packet = json.loads(text)
    except json.JSONDecodeError as error:
        raise EvidenceError(f"evidence packet {rel} is not valid JSON: {error}")
    return validate_evidence(packet, contents)
