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
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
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
    args = parser.parse_args()
    root = Path(args.root)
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
