#!/usr/bin/env python3
"""SHA-256 integrity seals for Mizan measurement records.

A seal binds, by exact-byte SHA-256 digests and domain-separated Merkle
roots, the four things a published result depends on:

* task generation (battery file, per-task seed/spec/prompt digests),
* the Lean ruler specification (every ``lean/*.lean`` file plus the
  pinned toolchain),
* raw records (run files, per-row digests, per-reply digests), and
* the published results (report file and the README results section).

What this proves, and what it does not:

* It is tamper-evident: changing any sealed byte, row, seed, prompt,
  Lean file, or table text after sealing changes a digest/root and the
  publish gate rejects the packet.  Deleting or reordering raw rows is
  caught by the per-row Merkle root, not only by the file digest.
* It does not prove the sealed bytes were honest when first written, it
  does not prove a model had not seen similar tasks in training, and a
  local-clock timestamp proves nothing about time.  A freshness claim
  is accepted only for a salted pre-run commitment anchored outside
  this repository (RFC 3161, a transparency log, or a public commit
  made before the model calls) with the salt revealed afterwards;
  hashing a small seed alone is dictionary-searchable and is not a
  commitment.  The current seal is retrospective and claims no
  freshness.
* Seals form a hash chain: a seal for the same run as its predecessor
  must keep the task-generation, Lean-ruler, and raw-record roots
  identical; only the published-results root may move (for example
  when the README table is rewritten).  A new run gets a new run id.

Per-run-file seals (``seal-run`` / ``verify-run``, 2026-12-21) are the
lightweight half of the same machinery, for run files the heavyweight
publish seal does not cover (it needs a battery, a report, a README
section, and the whole Lean ruler, so in practice only 3 of the 32
``runs/*.jsonl`` files were ever sealed).  A run seal binds one JSONL
file's exact bytes, every row digest, and an order-binding hash chain
over the rows, so a consistent reply+score edit, a deleted, inserted,
or reordered row, or a truncation is detected against the seal.  A
file with no seal is reported as ``legacy-unsealed`` (exit 3), never
as sealed.  ``kind`` is ``at-write`` (sealed when the run finished)
or ``post-hoc`` (sealed later over historical bytes: proves only
"unchanged since the post-hoc date", never honesty at write time).
Trust boundary, stated plainly: an attacker who can rewrite BOTH the
run file and its seal (recomputing every digest) is undetectable by
this tool alone; detection then needs an external anchor for
``seal_sha256`` (the publish evidence packet, a public commit, a
transparency log) recorded before the tampering.

At-write auto-sealing (2026-12-21): every run writer appends through
``append_sealed_row`` (the one shared helper; prep prompt files use
``write_sealed_rows``).  Each append fsyncs the row, then atomically
replaces the sidecar seal ``<file>.seal.json`` with a fresh seal over
the whole file, under an exclusive file lock, so concurrent writers
serialize and a crash leaves either the old seal over a verifiable
prefix plus a clearly labelled unsealed tail (status
``sealed-prefix-plus-unsealed-tail``, ``verify-run`` exit 4) or the
new complete seal -- never a false "complete".  Provenance is per
segment inside the sealed body: appending to a post-hoc-sealed file
yields ``kind: mixed`` with the old rows' segment still ``post-hoc``
and only the new rows ``at-write``; appending to a legacy unsealed
file is refused (the operator must first post-hoc seal it explicitly
or start a new file), so old rows are never retroactively labelled
at-write.  Appending after any tamper, after seal deletion, or onto
an unsealed tail is refused without modifying the file.  At-write
sealing proves rows are unchanged since each append was sealed; it
does not prove a row was honest when composed, and rewriting file +
seal together still needs the external anchor above.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import re
import tempfile
from datetime import datetime, timezone
from pathlib import Path

SCHEMA_VERSION = 1
DOMAIN = "mizan-integrity-seal-v1"
HEX64 = re.compile(r"^[0-9a-f]{64}$")
CATEGORIES = ("task_generation", "lean_ruler", "raw_records",
              "published_results")
IMMUTABLE_SAME_RUN = ("task_generation", "lean_ruler", "raw_records")
ANCHOR_TYPES = {"rfc3161", "transparency-log", "public-git-commit"}


class SealError(ValueError):
    """The integrity seal does not verify."""


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise SealError(message)


def canonical(value: object) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _leaf(category: str, value: object) -> bytes:
    return hashlib.sha256(
        f"{DOMAIN}\0{category}\0leaf\0".encode() + canonical(value)
    ).digest()


def merkle_root(category: str, leaves: list[object]) -> str:
    """Domain-separated Merkle root over canonical-JSON leaves."""
    if not leaves:
        return sha256_hex(f"{DOMAIN}\0{category}\0empty".encode())
    level = [_leaf(category, leaf) for leaf in leaves]
    while len(level) > 1:
        nxt = []
        for index in range(0, len(level), 2):
            left = level[index]
            right = level[index + 1] if index + 1 < len(level) else b""
            nxt.append(hashlib.sha256(
                f"{DOMAIN}\0{category}\0node\0".encode() + left + right
            ).digest())
        level = nxt
    return level[0].hex()


def file_entry(path: str, data: bytes) -> dict:
    return {"path": path, "sha256": sha256_hex(data), "bytes": len(data)}


def readme_section(text: str, heading: str) -> str:
    """The exact README section under ``heading`` up to the next ``## ``."""
    lines = text.splitlines(keepends=True)
    start = None
    for index, line in enumerate(lines):
        if line.rstrip("\n") == heading:
            start = index
            break
    _require(start is not None, f"README heading {heading!r} not found")
    end = len(lines)
    for index in range(start + 1, len(lines)):
        if lines[index].startswith("## "):
            end = index
            break
    return "".join(lines[start:end])


def _task_entries(battery: bytes) -> list[dict]:
    tasks = json.loads(battery.decode("utf-8"))
    _require(isinstance(tasks, list) and bool(tasks),
             "battery file must be a non-empty JSON list of tasks")
    entries = []
    for task in tasks:
        _require(isinstance(task, dict), "battery task must be an object")
        prompt = task.get("prompt")
        _require(isinstance(prompt, str), "battery task has no prompt text")
        prompt_sha = sha256_hex(prompt.encode("utf-8"))
        _require(task.get("prompt_sha256") == prompt_sha,
                 f"task {task.get('id')!r}: prompt_sha256 does not match "
                 "the prompt text")
        spec = {key: value for key, value in task.items()
                if key != "prompt_sha256"}
        entries.append({
            "id": task.get("id"),
            "family": task.get("family"),
            "seed": task.get("seed"),
            "prompt_sha256": prompt_sha,
            "task_sha256": sha256_hex(canonical(spec)),
        })
    return entries


def _raw_rows(data: bytes, path: str) -> list[dict]:
    rows = []
    for number, line in enumerate(data.decode("utf-8").splitlines(), 1):
        if not line.strip():
            continue
        row = json.loads(line)
        _require(isinstance(row, dict), f"{path}:{number}: row not an object")
        entry = {"path": path, "row": number, "id": row.get("id"),
                 "model": row.get("model"),
                 "prompt_sha256": row.get("prompt_sha256"),
                 "row_sha256": sha256_hex(canonical(row))}
        if isinstance(row.get("reply_verbatim"), str):
            entry["reply_sha256"] = sha256_hex(
                row["reply_verbatim"].encode("utf-8"))
        rows.append(entry)
    return rows


def build_seal(contents: dict[str, bytes], *, seal_id: str, run_id: str,
               engine_build: str, battery_path: str,
               raw_paths: list[str], report_path: str,
               readme_path: str = "README.md",
               readme_heading: str = "## Measured results "
                                    "(current-engine retest, 2026-12-20)",
               sequence: int = 1, previous_seal: dict | None = None,
               recorded_at_utc: str | None = None) -> dict:
    """Build a retrospective seal over the named files in ``contents``."""
    for path in [battery_path, report_path, readme_path, *raw_paths]:
        _require(path in contents, f"seal input {path!r} not in manifest")
    lean_paths = sorted(
        [rel for rel in contents
         if rel.startswith("lean/") and rel.endswith(".lean")]
        + (["lean-toolchain"] if "lean-toolchain" in contents else []))
    _require(bool(lean_paths), "no Lean specification files to seal")

    tasks = _task_entries(contents[battery_path])
    rows: list[dict] = []
    for path in raw_paths:
        rows.extend(_raw_rows(contents[path], path))
    section = readme_section(contents[readme_path].decode("utf-8"),
                             readme_heading)

    categories = {
        "task_generation": {
            "files": [file_entry(battery_path, contents[battery_path])],
            "task_count": len(tasks),
            "tasks": tasks,
        },
        "lean_ruler": {
            "files": [file_entry(rel, contents[rel]) for rel in lean_paths],
            "lean_file_count": sum(1 for rel in lean_paths
                                   if rel.endswith(".lean")),
        },
        "raw_records": {
            "files": [file_entry(rel, contents[rel]) for rel in raw_paths],
            "row_count": len(rows),
            "reply_count": sum(1 for row in rows if "reply_sha256" in row),
            "rows": rows,
        },
        "published_results": {
            "files": [file_entry(report_path, contents[report_path])],
            "readme_section": {
                "path": readme_path,
                "heading": readme_heading,
                "sha256": sha256_hex(section.encode("utf-8")),
                "bytes": len(section.encode("utf-8")),
            },
        },
    }
    for name, category in categories.items():
        category["root_sha256"] = _category_root(name, category)

    seal = {
        "schema_version": SCHEMA_VERSION,
        "seal_id": seal_id,
        "sequence": sequence,
        "previous_seal_sha256": (previous_seal or {}).get("seal_sha256"),
        "run_id": run_id,
        "engine_build": engine_build,
        "recorded_at_utc": recorded_at_utc or datetime.now(
            timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "timestamp": {
            "source": "local-system-clock",
            "trust": "untrusted-retrospective",
            "external_anchor": None,
        },
        "commitment": {
            "phase": "retrospective",
            "salted": False,
            "freshness_claim": False,
        },
        "categories": categories,
        "limits": [
            "Tamper-evident only: a matching seal shows sealed bytes did "
            "not change after sealing, not that they were honest when "
            "first written.",
            "No freshness or non-contamination proof: this seal was "
            "recorded after the run, its timestamp is a local clock, "
            "and a hash cannot show what a model saw in training.",
            "Seed values are public and small; hashing them is not a "
            "secret commitment. A future freshness claim needs a "
            "salted pre-run commitment anchored outside this "
            "repository before the model calls, revealed afterwards.",
        ],
    }
    if previous_seal is not None:
        _require(previous_seal.get("seal_sha256") is not None,
                 "previous seal has no seal_sha256")
        if previous_seal.get("run_id") == run_id:
            for name in IMMUTABLE_SAME_RUN:
                _require(
                    categories[name]["root_sha256"]
                    == previous_seal["categories"][name]["root_sha256"],
                    f"same-run reseal changed the {name} root; task, "
                    "ruler, and raw-record roots are immutable for a run")
    seal["seal_sha256"] = sha256_hex(canonical(
        {key: value for key, value in seal.items()
         if key != "seal_sha256"}))
    return seal


def _category_root(name: str, category: dict) -> str:
    leaves: list[object] = [{"file": entry}
                            for entry in category.get("files", [])]
    if name == "task_generation":
        leaves += [{"task": entry} for entry in category.get("tasks", [])]
    elif name == "raw_records":
        leaves += [{"row": entry} for entry in category.get("rows", [])]
    elif name == "published_results":
        leaves.append({"readme_section": category.get("readme_section")})
    return merkle_root(name, leaves)


def _check_hex(value: object, what: str) -> str:
    _require(isinstance(value, str) and HEX64.match(value) is not None,
             f"{what} must be a lowercase SHA-256 hex digest")
    return value


def verify_seal(seal: object, contents: dict[str, bytes],
                previous_seal: dict | None = None) -> dict:
    """Verify a seal against frozen manifest contents. Raises SealError."""
    _require(isinstance(seal, dict), "integrity seal must be an object")
    _require(seal.get("schema_version") == SCHEMA_VERSION,
             "integrity seal schema_version must be 1")
    for field in ("seal_id", "run_id", "engine_build", "recorded_at_utc"):
        _require(isinstance(seal.get(field), str) and seal[field].strip(),
                 f"integrity seal {field} must be a non-empty string")
    try:
        datetime.strptime(seal["recorded_at_utc"], "%Y-%m-%dT%H:%M:%SZ")
    except ValueError:
        raise SealError("integrity seal recorded_at_utc must be "
                        "YYYY-MM-DDTHH:MM:SSZ")
    _require(isinstance(seal.get("sequence"), int) and seal["sequence"] >= 1,
             "integrity seal sequence must be a positive int")

    timestamp = seal.get("timestamp")
    _require(isinstance(timestamp, dict), "seal timestamp must be an object")
    commitment = seal.get("commitment")
    _require(isinstance(commitment, dict), "seal commitment must be an object")
    if commitment.get("freshness_claim") is True:
        anchor = timestamp.get("external_anchor")
        _require(commitment.get("phase") == "pre-run"
                 and commitment.get("salted") is True
                 and isinstance(anchor, dict)
                 and anchor.get("type") in ANCHOR_TYPES
                 and isinstance(anchor.get("reference"), str)
                 and bool(anchor["reference"].strip()),
                 "freshness_claim requires a salted pre-run commitment "
                 "with an external anchor; a hash and a local clock "
                 "cannot prove tasks were unseen in training")

    categories = seal.get("categories")
    _require(isinstance(categories, dict)
             and set(categories) == set(CATEGORIES),
             f"seal categories must be exactly {sorted(CATEGORIES)}")
    for name in CATEGORIES:
        category = categories[name]
        _require(isinstance(category, dict), f"seal {name} must be an object")
        files = category.get("files")
        _require(isinstance(files, list) and bool(files),
                 f"seal {name}.files must be a non-empty list")
        for entry in files:
            _require(isinstance(entry, dict), f"seal {name} file entry")
            path = entry.get("path")
            _require(isinstance(path, str) and path in contents,
                     f"seal {name}: {path!r} is not in the frozen manifest")
            actual = file_entry(path, contents[path])
            _require(entry.get("sha256") == actual["sha256"]
                     and entry.get("bytes") == actual["bytes"],
                     f"seal {name}: {path} digest/size differs from the "
                     "sealed original; tampered or resealed records "
                     "cannot publish under this seal")
        _check_hex(category.get("root_sha256"), f"seal {name}.root_sha256")
        _require(category["root_sha256"] == _category_root(name, category),
                 f"seal {name}: Merkle root does not recompute")

    # Re-derive the semantic leaves from the frozen bytes, so a seal
    # cannot merely assert task/row digests that the files do not have.
    battery_path = categories["task_generation"]["files"][0]["path"]
    _require(_task_entries(contents[battery_path])
             == categories["task_generation"].get("tasks"),
             "seal task_generation tasks do not re-derive from the battery")
    _require(categories["task_generation"].get("task_count")
             == len(categories["task_generation"]["tasks"]),
             "seal task_count mismatch")
    lean_in_manifest = sorted(
        [rel for rel in contents
         if rel.startswith("lean/") and rel.endswith(".lean")]
        + (["lean-toolchain"] if "lean-toolchain" in contents else []))
    _require([entry["path"] for entry in categories["lean_ruler"]["files"]]
             == lean_in_manifest,
             "seal lean_ruler must cover every lean/*.lean file plus "
             "lean-toolchain in the manifest, no more and no less")
    rows: list[dict] = []
    for entry in categories["raw_records"]["files"]:
        rows.extend(_raw_rows(contents[entry["path"]], entry["path"]))
    _require(rows == categories["raw_records"].get("rows"),
             "seal raw_records rows do not re-derive from the raw files")
    _require(categories["raw_records"].get("row_count") == len(rows),
             "seal raw row_count mismatch")
    section_entry = categories["published_results"].get("readme_section")
    _require(isinstance(section_entry, dict),
             "seal published_results.readme_section is required")
    section = readme_section(
        contents[section_entry["path"]].decode("utf-8"),
        section_entry["heading"])
    _require(section_entry.get("sha256")
             == sha256_hex(section.encode("utf-8")),
             "seal README results section differs from the sealed table")

    expected = sha256_hex(canonical(
        {key: value for key, value in seal.items()
         if key != "seal_sha256"}))
    _require(seal.get("seal_sha256") == expected,
             "seal_sha256 does not recompute over the seal body")

    if previous_seal is not None:
        _require(seal.get("previous_seal_sha256")
                 == previous_seal.get("seal_sha256"),
                 "seal chain: previous_seal_sha256 does not link to the "
                 "previous seal")
        _require(seal["sequence"] == previous_seal.get("sequence", 0) + 1,
                 "seal chain: sequence must increment by one")
        if previous_seal.get("run_id") == seal["run_id"]:
            for name in IMMUTABLE_SAME_RUN:
                _require(
                    categories[name]["root_sha256"]
                    == previous_seal["categories"][name]["root_sha256"],
                    f"seal chain: same-run {name} root changed; a table "
                    "update may not move the task, ruler, or raw roots")
    elif seal["sequence"] != 1:
        _require(seal.get("previous_seal_sha256") is not None,
                 "seal sequence > 1 must link a previous seal")

    return {
        "seal_id": seal["seal_id"],
        "run_id": seal["run_id"],
        "seal_sha256": seal["seal_sha256"],
        "roots": {name: categories[name]["root_sha256"]
                  for name in CATEGORIES},
        "task_count": categories["task_generation"]["task_count"],
        "lean_file_count": categories["lean_ruler"]["lean_file_count"],
        "raw_row_count": categories["raw_records"]["row_count"],
        "reply_count": categories["raw_records"]["reply_count"],
    }


RUN_SEAL_SCHEMA = "mizan-run-seal-v1"
RUN_MANIFEST_SCHEMA = "mizan-run-seal-manifest-v1"
# Segment kinds are the two honest provenances; a seal covering both
# (post-hoc history + at-write appends) is kind "mixed" and must carry
# explicit segments, so no row's provenance is ever upgraded silently.
RUN_SEGMENT_KINDS = ("at-write", "post-hoc")
RUN_SEAL_KINDS = ("at-write", "post-hoc", "mixed")


def _chained_rows(data: bytes, path: str) -> tuple[list[dict], str]:
    """Per-row digests (as in raw_records) plus an order hash chain.

    Raises SealError on any non-JSON / non-object line, so a truncated
    or corrupt file cannot be sealed silently.  Blank lines are
    covered by the whole-file digest, not by row entries.
    """
    try:
        rows = _raw_rows(data, path)
    except (ValueError, UnicodeDecodeError) as error:
        raise SealError(
            f"{path}: not clean JSONL rows ({error}); a truncated or "
            "corrupt run file fails closed, it is never sealed or "
            "verified as-is") from error
    chain = sha256_hex(f"{DOMAIN}\0run-seal\0genesis\0{path}".encode())
    for entry in rows:
        chain = sha256_hex(
            f"{DOMAIN}\0run-seal\0row\0{chain}\0"
            f"{entry['row_sha256']}".encode())
        entry["chain_sha256"] = chain
    return rows, chain


def _segment_chain_head(rows: list[dict], path: str, row_end: int) -> str:
    """Hash-chain head after the first ``row_end`` rows (genesis if 0)."""
    if row_end == 0:
        return sha256_hex(f"{DOMAIN}\0run-seal\0genesis\0{path}".encode())
    return rows[row_end - 1]["chain_sha256"]


def _normalize_segments(segments: object, rows: list[dict],
                        path: str) -> list[dict]:
    """Validate provenance segments: contiguous cover of all rows.

    Each segment is ``{kind, row_start, row_end}`` (row_end exclusive);
    the chain head at each boundary is recomputed from the rows, so a
    boundary moved without fixing the chain head is detected even if
    the seal digest is recomputed.  Adjacent same-kind segments merge.
    """
    _require(isinstance(segments, list) and bool(segments),
             "run seal segments must be a non-empty list")
    normalized: list[dict] = []
    cursor = 0
    for segment in segments:
        _require(isinstance(segment, dict),
                 "run seal segment must be an object")
        kind = segment.get("kind")
        _require(kind in RUN_SEGMENT_KINDS,
                 f"run seal segment kind must be one of "
                 f"{RUN_SEGMENT_KINDS}")
        start, end = segment.get("row_start"), segment.get("row_end")
        _require(isinstance(start, int) and isinstance(end, int)
                 and start == cursor and cursor <= end <= len(rows),
                 "run seal segments must cover rows contiguously "
                 "from 0 with no gap, overlap, or overrun")
        if normalized and normalized[-1]["kind"] == kind:
            normalized[-1]["row_end"] = end
        else:
            normalized.append({"kind": kind, "row_start": start,
                               "row_end": end})
        cursor = end
    _require(cursor == len(rows),
             "run seal segments must cover every row")
    for segment in normalized:
        segment["chain_head_sha256"] = _segment_chain_head(
            rows, path, segment["row_end"])
    return normalized


def _segments_kind(segments: list[dict]) -> str:
    kinds = {segment["kind"] for segment in segments}
    return kinds.pop() if len(kinds) == 1 else "mixed"


def build_run_seal(data: bytes, *, path: str, kind: str,
                   segments: list[dict] | None = None,
                   recorded_at_utc: str | None = None) -> dict:
    """Seal one JSONL run file's exact bytes and row order.

    ``segments`` records per-row-range provenance (see
    ``_normalize_segments``); without it the whole file is one segment
    of ``kind``.  ``kind`` must agree with the segments: "mixed" iff
    they span both provenances.
    """
    _require(kind in RUN_SEAL_KINDS,
             f"run seal kind must be one of {RUN_SEAL_KINDS}")
    _require(isinstance(path, str) and bool(path.strip()),
             "run seal path must be a non-empty string")
    rows, chain_head = _chained_rows(data, path)
    if segments is None:
        _require(kind in RUN_SEGMENT_KINDS,
                 "a mixed run seal requires explicit segments")
        segments = [{"kind": kind, "row_start": 0,
                     "row_end": len(rows)}]
    segments = _normalize_segments(segments, rows, path)
    _require(_segments_kind(segments) == kind,
             f"run seal kind {kind!r} disagrees with its segments "
             f"({_segments_kind(segments)!r}); provenance labels must "
             "match the segments they summarize")
    seal = {
        "schema": RUN_SEAL_SCHEMA,
        "kind": kind,
        "segments": segments,
        "path": path,
        "recorded_at_utc": recorded_at_utc or datetime.now(
            timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "timestamp": {"source": "local-system-clock",
                      "trust": "untrusted-retrospective",
                      "external_anchor": None},
        "file": file_entry(path, data),
        "row_count": len(rows),
        "reply_count": sum(1 for row in rows if "reply_sha256" in row),
        "rows": rows,
        "rows_root_sha256": merkle_root("run_rows", rows),
        "chain_head_sha256": chain_head,
        "limits": [
            "Tamper-evident only against this seal: a consistent "
            "reply+score edit, row deletion/insertion/reordering, or "
            "truncation after sealing changes a digest and fails "
            "verification.",
            ("Post-hoc seal: proves the bytes are unchanged since "
             "the recorded date only; it cannot prove the rows were "
             "honest when first written."
             if kind == "post-hoc" else
             "Mixed seal: post-hoc segments prove unchanged since "
             "their post-hoc sealing only; at-write segments prove "
             "unchanged since each append was sealed. Neither proves "
             "rows were honest when first written, and no post-hoc "
             "row is upgraded by later at-write appends."
             if kind == "mixed" else
             "At-write seal: proves the bytes are unchanged since "
             "sealing; it cannot prove the rows were honest when "
             "first written."),
            "An attacker who rewrites both the run file and this "
            "seal is undetectable without an external anchor for "
            "seal_sha256 recorded before the tampering.",
        ],
    }
    seal["seal_sha256"] = sha256_hex(canonical(
        {key: value for key, value in seal.items()
         if key != "seal_sha256"}))
    return seal


def verify_run_seal(seal: object, data: bytes,
                    expected_path: str | None = None) -> dict:
    """Verify one run seal against exact bytes. Raises SealError."""
    _require(isinstance(seal, dict), "run seal must be an object")
    _require(seal.get("schema") == RUN_SEAL_SCHEMA,
             f"run seal schema must be {RUN_SEAL_SCHEMA!r}")
    _require(seal.get("kind") in RUN_SEAL_KINDS,
             f"run seal kind must be one of {RUN_SEAL_KINDS}")
    path = seal.get("path")
    _require(isinstance(path, str) and bool(path.strip()),
             "run seal path must be a non-empty string")
    if expected_path is not None:
        # A seal labelled with a bare basename (file outside the rust
        # tree, e.g. legacy parent runs/ or a temp dir) matches that
        # basename anywhere; the exact-byte digest still binds the
        # content, the path is only a label.
        _require(path == expected_path
                 or ("/" not in path
                     and path == expected_path.rsplit("/", 1)[-1]),
                 f"run seal is for {path!r}, not {expected_path!r}")
    try:
        datetime.strptime(seal["recorded_at_utc"], "%Y-%m-%dT%H:%M:%SZ")
    except (KeyError, TypeError, ValueError):
        raise SealError("run seal recorded_at_utc must be "
                        "YYYY-MM-DDTHH:MM:SSZ")
    _require(seal.get("file") == file_entry(path, data),
             f"run seal: {path} digest/size differs from the sealed "
             "original; a consistent reply+score edit is still an edit")
    rows, chain_head = _chained_rows(data, path)
    _require(seal.get("rows") == rows,
             f"run seal: {path} rows do not re-derive (row edited, "
             "deleted, inserted, or reordered)")
    _require(seal.get("row_count") == len(rows),
             "run seal row_count mismatch")
    _check_hex(seal.get("rows_root_sha256"), "run seal rows_root")
    _require(seal["rows_root_sha256"] == merkle_root("run_rows", rows),
             "run seal rows Merkle root does not recompute")
    _require(seal.get("chain_head_sha256") == chain_head,
             "run seal hash-chain head does not recompute")
    if "segments" in seal:
        segments = _normalize_segments(seal["segments"], rows, path)
        _require(segments == seal["segments"],
                 "run seal segments do not re-derive (boundary moved "
                 "or chain head forged)")
        _require(_segments_kind(segments) == seal["kind"],
                 "run seal kind disagrees with its segments")
    else:
        # Pre-segment seals (2026-12-21 post-hoc manifest): one
        # implicit segment of the seal's kind; "mixed" is impossible
        # without explicit segments.
        _require(seal["kind"] in RUN_SEGMENT_KINDS,
                 "a mixed run seal requires explicit segments")
        segments = _normalize_segments(
            [{"kind": seal["kind"], "row_start": 0,
              "row_end": len(rows)}], rows, path)
    expected = sha256_hex(canonical(
        {key: value for key, value in seal.items()
         if key != "seal_sha256"}))
    _require(seal.get("seal_sha256") == expected,
             "run seal_sha256 does not recompute over the seal body; "
             "the seal file itself was edited")
    return {"status": "sealed-verified", "kind": seal["kind"],
            "segments": segments,
            "path": path, "row_count": len(rows),
            "reply_count": seal["reply_count"],
            "seal_sha256": seal["seal_sha256"],
            "chain_head_sha256": chain_head}


def inspect_run_file(data: bytes, seal: object | None,
                     expected_path: str | None = None) -> dict:
    """Classify a run file: verified, legacy, partial, or tampered.

    Statuses: ``sealed-verified``; ``legacy-unsealed`` (no seal, no
    digest claim, never passes as sealed);
    ``sealed-prefix-plus-unsealed-tail`` (the seal verifies exactly
    over a byte prefix and extra bytes follow -- the crash-between-
    row-write-and-seal-update state, or an unsealed append; the tail
    is labelled, never silently adopted).  Anything else raises
    SealError: tamper is not a status, it is a failure.
    """
    if seal is None:
        return {"status": "legacy-unsealed", "path": expected_path,
                "bytes": len(data),
                "sha256_unanchored": sha256_hex(data)}
    try:
        return verify_run_seal(seal, data, expected_path=expected_path)
    except SealError:
        pass
    # Partial-state detection: the seal must verify over the exact
    # byte prefix it claims, with a non-empty tail after it.  A seal
    # whose own digest does not recompute cannot claim a prefix.
    _require(isinstance(seal, dict)
             and seal.get("schema") == RUN_SEAL_SCHEMA,
             "run seal does not verify and is not a run seal")
    _require(seal.get("seal_sha256") == sha256_hex(canonical(
        {key: value for key, value in seal.items()
         if key != "seal_sha256"})),
        "run seal does not verify; seal_sha256 does not recompute "
        "over the seal body, so no sealed prefix can be claimed")
    entry = seal.get("file")
    _require(isinstance(entry, dict)
             and isinstance(entry.get("bytes"), int)
             and 0 <= entry["bytes"] < len(data),
             "run seal does not verify against the file (tampered, "
             "truncated, or rows edited/deleted/inserted/reordered)")
    prefix, tail = data[:entry["bytes"]], data[entry["bytes"]:]
    summary = verify_run_seal(seal, prefix, expected_path=expected_path)
    try:
        tail_rows, _ = _chained_rows(tail, summary["path"])
        tail_state = "whole-rows"
    except SealError:
        tail_rows, tail_state = [], "partial-line"
    return {"status": "sealed-prefix-plus-unsealed-tail",
            "kind": summary["kind"], "segments": summary["segments"],
            "path": summary["path"],
            "sealed_row_count": summary["row_count"],
            "sealed_bytes": entry["bytes"],
            "unsealed_tail_bytes": len(tail),
            "unsealed_tail_rows": len(tail_rows),
            "unsealed_tail_state": tail_state,
            "seal_sha256": summary["seal_sha256"]}


def classify_run_file(data: bytes, seal: object | None,
                      expected_path: str | None = None) -> dict:
    """Backward-compatible alias for :func:`inspect_run_file`."""
    return inspect_run_file(data, seal, expected_path=expected_path)


def run_seal_sidecar(path: str | Path) -> Path:
    """Sidecar seal path for a run file: ``<file>.seal.json``."""
    return Path(str(path) + ".seal.json")


def _seal_label(path: Path) -> str:
    """Label recorded in the seal: rust-relative if inside the tree
    (``runs/x.jsonl``, matching the manifest convention), else the
    bare basename (legacy parent ``runs/``, temp dirs)."""
    root = Path(__file__).resolve().parents[1]
    try:
        return path.resolve().relative_to(root).as_posix()
    except ValueError:
        return path.name


def _fsync_dir(directory: Path) -> None:
    fd = os.open(directory, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _atomic_write(path: Path, data: bytes) -> None:
    """Write via temp file + fsync + os.replace + dir fsync, so a
    crash leaves the old file or the new file, never a torn one."""
    fd, tmp = tempfile.mkstemp(dir=path.parent,
                               prefix=path.name + ".tmp-")
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(tmp, path)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise
    _fsync_dir(path.parent)


def _load_sidecar_seal(path: Path) -> dict | None:
    sidecar = run_seal_sidecar(path)
    if not sidecar.is_file():
        return None
    try:
        seal = json.loads(sidecar.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise SealError(
            f"{sidecar}: sidecar seal is unreadable ({error}); "
            "refusing to append -- repair or remove it explicitly, "
            "the run file was not modified") from error
    _require(isinstance(seal, dict),
             f"{sidecar}: sidecar seal is not an object; refusing "
             "to append, the run file was not modified")
    return seal


def _check_appendable(path: Path, data: bytes,
                      seal: dict | None) -> list[dict]:
    """Return existing provenance segments, or refuse the append.

    Refusals (file never modified): legacy unsealed non-empty file
    (old rows must not be retroactively labelled at-write -- post-hoc
    seal it explicitly first, or start a new file); tampered file or
    seal; unsealed tail after a sealed prefix (crash state -- the
    tail's provenance is unknown, so it is never adopted silently).
    """
    if seal is None:
        _require(not data.strip(),
                 f"{path}: legacy unsealed run file; refusing to "
                 "append, because the existing rows would be "
                 "retroactively labelled at-write. Post-hoc seal it "
                 f"explicitly first (seal-run --kind post-hoc --out "
                 f"{run_seal_sidecar(path)}), after which appends "
                 "chain as an explicit mixed seal, or start a new "
                 "file. The file was not modified")
        return []
    result = inspect_run_file(data, seal, expected_path=_seal_label(path))
    _require(result["status"] == "sealed-verified",
             f"{path}: {result['status']} "
             f"(sealed rows {result.get('sealed_row_count')}, "
             f"unsealed tail {result.get('unsealed_tail_bytes')} "
             f"bytes/{result.get('unsealed_tail_state')}); refusing "
             "to append onto an unsealed tail whose provenance is "
             "unknown. Truncate the tail back to the sealed prefix "
             "or post-hoc seal the whole file explicitly. The file "
             "was not modified")
    return result["segments"]


def _write_seal_sidecar(path: Path, data: bytes,
                        segments: list[dict]) -> dict:
    seal = build_run_seal(data, path=_seal_label(path),
                          kind=_segments_kind(segments),
                          segments=segments)
    _atomic_write(run_seal_sidecar(path),
                  (json.dumps(seal, ensure_ascii=False, indent=1)
                   + "\n").encode("utf-8"))
    return seal


def append_sealed_row(path: str | Path, row: dict) -> dict:
    """Append one row to a run file and re-seal it at-write.

    The one shared writer for every measurement runner.  Order under
    an exclusive lock on the run file (concurrent writers serialize;
    provider-error rows seal exactly like scored rows -- no-data
    stays no-data): verify the existing seal over the existing bytes
    (refuse legacy/tampered/partial, file unmodified), append the
    row, flush + fsync, then atomically replace the sidecar seal
    with a seal over the whole file whose new row is an at-write
    segment.  A crash between the row fsync and the seal replace
    leaves a labelled sealed-prefix-plus-unsealed-tail state, never
    a false complete seal.  Returns the new seal summary.
    """
    _require(isinstance(row, dict), "run row must be an object")
    line = (json.dumps(row, ensure_ascii=False) + "\n").encode("utf-8")
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() and run_seal_sidecar(path).is_file():
        raise SealError(
            f"{path}: run file is missing but its sidecar seal "
            "exists (deleted run file?); refusing to recreate it "
            "under the old seal")
    with open(path, "a+b") as lock_handle:
        fcntl.flock(lock_handle, fcntl.LOCK_EX)
        data = path.read_bytes()
        segments = _check_appendable(path, data,
                                     _load_sidecar_seal(path))
        separator = b"" if not data or data.endswith(b"\n") else b"\n"
        with open(path, "ab") as handle:
            handle.write(separator + line)
            handle.flush()
            os.fsync(handle.fileno())
        row_count = sum(s["row_end"] - s["row_start"]
                        for s in segments)
        segments = _normalize_segments(
            segments + [{"kind": "at-write", "row_start": row_count,
                         "row_end": row_count + 1}],
            _chained_rows(data + separator + line,
                          _seal_label(path))[0],
            _seal_label(path))
        seal = _write_seal_sidecar(path, data + separator + line,
                                   segments)
    return verify_run_seal(seal, data + separator + line,
                           expected_path=_seal_label(path))


def write_sealed_rows(path: str | Path, rows: list[dict]) -> dict:
    """Overwrite a prep/prompt JSONL file whole and seal it at-write.

    Only for deterministic prep outputs, never measurement evidence:
    overwriting a legacy, post-hoc, mixed, tampered, or partial file
    is refused (history is not destroyed silently -- use a new
    filename); overwriting a verified at-write prep file or creating
    a new one reseals at-write.  A crash mid-overwrite leaves bytes
    the old seal does not verify: labelled failure, never complete.
    """
    for row in rows:
        _require(isinstance(row, dict), "run row must be an object")
    data = b"".join(
        (json.dumps(row, ensure_ascii=False) + "\n").encode("utf-8")
        for row in rows)
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() and run_seal_sidecar(path).is_file():
        raise SealError(
            f"{path}: file is missing but its sidecar seal exists; "
            "refusing to recreate it under the old seal")
    with open(path, "a+b") as lock_handle:
        fcntl.flock(lock_handle, fcntl.LOCK_EX)
        existing = path.read_bytes()
        seal = _load_sidecar_seal(path)
        if seal is None:
            _require(not existing.strip(),
                     f"{path}: legacy unsealed file; refusing to "
                     "overwrite it (history would be destroyed "
                     "silently). Use a new filename. The file was "
                     "not modified")
        else:
            result = inspect_run_file(
                existing, seal, expected_path=_seal_label(path))
            _require(result["status"] == "sealed-verified"
                     and result["kind"] == "at-write",
                     f"{path}: refusing to overwrite a "
                     f"{result['status']}/{result.get('kind')} file; "
                     "only a verified at-write prep file may be "
                     "regenerated. Use a new filename. The file "
                     "was not modified")
        with open(path, "wb") as handle:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        segments = [{"kind": "at-write", "row_start": 0,
                     "row_end": len(rows)}]
        seal = _write_seal_sidecar(path, data, segments)
    return verify_run_seal(seal, data, expected_path=_seal_label(path))


def build_run_manifest(seals: list[dict], *,
                       recorded_at_utc: str | None = None) -> dict:
    """One manifest binding many per-file run seals (post-hoc batch)."""
    paths = [seal.get("path") for seal in seals]
    _require(bool(seals) and len(set(paths)) == len(paths),
             "run manifest needs a non-empty, duplicate-free seal list")
    manifest = {
        "schema": RUN_MANIFEST_SCHEMA,
        "recorded_at_utc": recorded_at_utc or datetime.now(
            timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "file_count": len(seals),
        "row_count": sum(seal["row_count"] for seal in seals),
        "kinds": {kind: sum(1 for seal in seals
                             if seal["kind"] == kind)
                  for kind in RUN_SEAL_KINDS},
        "seals": seals,
        "limits": [
            "Each entry keeps its own kind: post-hoc entries prove "
            "unchanged-since-the-recorded-date only, never honesty "
            "at write time.",
            "Rewriting a run file together with this manifest is "
            "undetectable without an external anchor for "
            "manifest_sha256 recorded before the tampering.",
        ],
    }
    manifest["manifest_sha256"] = sha256_hex(canonical(
        {key: value for key, value in manifest.items()
         if key != "manifest_sha256"}))
    return manifest


def verify_run_manifest(manifest: object,
                        contents: dict[str, bytes]) -> dict:
    """Verify every manifest entry against frozen contents."""
    _require(isinstance(manifest, dict)
             and manifest.get("schema") == RUN_MANIFEST_SCHEMA,
             f"run manifest schema must be {RUN_MANIFEST_SCHEMA!r}")
    seals = manifest.get("seals")
    _require(isinstance(seals, list) and bool(seals),
             "run manifest seals must be a non-empty list")
    expected = sha256_hex(canonical(
        {key: value for key, value in manifest.items()
         if key != "manifest_sha256"}))
    _require(manifest.get("manifest_sha256") == expected,
             "manifest_sha256 does not recompute; the manifest "
             "itself was edited")
    summaries = []
    for seal in seals:
        path = seal.get("path") if isinstance(seal, dict) else None
        _require(isinstance(path, str) and path in contents,
                 f"run manifest: {path!r} is not in the contents")
        summaries.append(verify_run_seal(seal, contents[path],
                                         expected_path=path))
    _require(manifest.get("file_count") == len(summaries),
             "run manifest file_count mismatch")
    return {"status": "sealed-verified",
            "file_count": len(summaries),
            "row_count": sum(s["row_count"] for s in summaries),
            "manifest_sha256": manifest["manifest_sha256"],
            "files": summaries}


def _run_seal_cli(args, root: Path) -> int:
    """Exit codes: 0 sealed-verified, 3 legacy/uncovered, 4 sealed
    prefix plus unsealed tail (crash/partial), 1 failure/tamper."""
    try:
        if args.command == "seal-run":
            seal = build_run_seal((root / args.file).read_bytes(),
                                  path=args.file, kind=args.kind)
            Path(args.out).write_text(
                json.dumps(seal, ensure_ascii=False, indent=1) + "\n",
                encoding="utf-8")
            print(json.dumps(verify_run_seal(
                seal, (root / args.file).read_bytes(),
                expected_path=args.file), indent=1))
            return 0
        if args.command == "verify-run":
            data = (root / args.file).read_bytes()
            seal = None
            seal_path = args.seal
            if seal_path is None:
                # Auto-sealed runs carry a sidecar; discover it so
                # verify-run needs no --seal for them.
                sidecar = run_seal_sidecar(root / args.file)
                if sidecar.is_file():
                    seal_path = str(sidecar.relative_to(root)) \
                        if sidecar.is_relative_to(root) else str(sidecar)
            if seal_path and Path(seal_path).is_file():
                seal = json.loads(
                    Path(seal_path).read_text(encoding="utf-8"))
            elif seal_path and (root / seal_path).is_file():
                seal = json.loads(
                    (root / seal_path).read_text(encoding="utf-8"))
            result = inspect_run_file(data, seal,
                                      expected_path=args.file)
            print(json.dumps(result, indent=1))
            if result["status"] == "legacy-unsealed":
                return 0 if args.allow_legacy else 3
            if result["status"] == "sealed-prefix-plus-unsealed-tail":
                return 4
            return 0
        if args.command == "seal-manifest":
            paths = sorted(p.relative_to(root).as_posix()
                           for p in root.glob(args.glob) if p.is_file())
            _require(bool(paths), f"no files match {args.glob!r}")
            manifest = build_run_manifest([
                build_run_seal((root / path).read_bytes(), path=path,
                               kind=args.kind) for path in paths])
            Path(args.out).write_text(
                json.dumps(manifest, ensure_ascii=False, indent=1)
                + "\n", encoding="utf-8")
            contents = {path: (root / path).read_bytes()
                        for path in paths}
            summary = verify_run_manifest(manifest, contents)
            print(json.dumps({k: summary[k] for k in
                              ("status", "file_count", "row_count",
                               "manifest_sha256")}, indent=1))
            return 0
        # verify-manifest
        manifest = json.loads(
            (root / args.manifest).read_text(encoding="utf-8"))
        contents = {}
        for seal in manifest.get("seals", []):
            path = seal.get("path")
            if isinstance(path, str) and (root / path).is_file():
                contents[path] = (root / path).read_bytes()
        summary = verify_run_manifest(manifest, contents)
        uncovered = []
        if args.glob:
            covered = {seal["path"] for seal in manifest["seals"]}
            uncovered = sorted(
                p.relative_to(root).as_posix()
                for p in root.glob(args.glob)
                if p.is_file()
                and p.relative_to(root).as_posix() not in covered)
        print(json.dumps({
            "status": summary["status"],
            "file_count": summary["file_count"],
            "row_count": summary["row_count"],
            "manifest_sha256": summary["manifest_sha256"],
            "uncovered_legacy_files": uncovered}, indent=1))
        return 3 if uncovered else 0
    except (SealError, OSError, ValueError) as error:
        print(f"FAIL: {error}")
        return 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    create = sub.add_parser("create")
    create.add_argument("--root", default=".")
    create.add_argument("--out", required=True)
    create.add_argument("--seal-id", required=True)
    create.add_argument("--run-id", required=True)
    create.add_argument("--engine-build", required=True)
    create.add_argument("--battery", required=True)
    create.add_argument("--raw", action="append", required=True)
    create.add_argument("--report", required=True)
    create.add_argument("--readme-heading", required=True)
    verify = sub.add_parser("verify")
    verify.add_argument("--root", default=".")
    verify.add_argument("--seal", required=True)
    seal_run = sub.add_parser("seal-run")
    seal_run.add_argument("--root", default=".")
    seal_run.add_argument("--file", required=True)
    seal_run.add_argument("--out", required=True)
    seal_run.add_argument("--kind", required=True,
                          choices=RUN_SEGMENT_KINDS)
    verify_run = sub.add_parser("verify-run")
    verify_run.add_argument("--root", default=".")
    verify_run.add_argument("--file", required=True)
    verify_run.add_argument("--seal")
    verify_run.add_argument("--allow-legacy", action="store_true",
                            help="exit 0 for legacy-unsealed (the "
                                 "status is still printed as such)")
    seal_manifest = sub.add_parser("seal-manifest")
    seal_manifest.add_argument("--root", default=".")
    seal_manifest.add_argument("--glob", required=True,
                               help="e.g. 'runs/*.jsonl'")
    seal_manifest.add_argument("--out", required=True)
    seal_manifest.add_argument("--kind", required=True,
                               choices=RUN_SEGMENT_KINDS)
    verify_manifest = sub.add_parser("verify-manifest")
    verify_manifest.add_argument("--root", default=".")
    verify_manifest.add_argument("--manifest", required=True)
    verify_manifest.add_argument("--glob",
                                 help="also report files matching "
                                      "this glob that the manifest "
                                      "does not cover (legacy)")
    args = parser.parse_args()
    root = Path(args.root)
    if args.command in ("seal-run", "verify-run", "seal-manifest",
                        "verify-manifest"):
        return _run_seal_cli(args, root)
    # Load only what a seal can reference (named inputs, README, and
    # the Lean specification), never generated data trees.
    wanted = {"README.md", "lean-toolchain"}
    if args.command == "create":
        wanted.update([args.battery, args.report, *args.raw])
    else:
        wanted.add(args.seal)
        seal_preview = json.loads(
            (root / args.seal).read_text(encoding="utf-8"))
        for category in seal_preview.get("categories", {}).values():
            for entry in category.get("files", []):
                wanted.add(entry["path"])
        section = (seal_preview.get("categories", {})
                   .get("published_results", {}).get("readme_section", {}))
        if section.get("path"):
            wanted.add(section["path"])
    contents = {rel: (root / rel).read_bytes() for rel in sorted(wanted)
                if (root / rel).is_file()}
    for path in sorted((root / "lean").glob("*.lean")):
        contents[path.relative_to(root).as_posix()] = path.read_bytes()
    if args.command == "create":
        seal = build_seal(
            contents, seal_id=args.seal_id, run_id=args.run_id,
            engine_build=args.engine_build, battery_path=args.battery,
            raw_paths=args.raw, report_path=args.report,
            readme_heading=args.readme_heading)
        Path(args.out).write_text(
            json.dumps(seal, ensure_ascii=False, indent=1) + "\n",
            encoding="utf-8")
        print(json.dumps(verify_seal(seal, contents), indent=1))
    else:
        seal = json.loads((root / args.seal).read_text(encoding="utf-8"))
        print(json.dumps(verify_seal(seal, contents), indent=1))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
