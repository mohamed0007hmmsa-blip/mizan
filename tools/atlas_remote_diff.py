#!/usr/bin/env python3
"""Code Atlas local-vs-remote diff layer (Mohamed, 2026-12-20).

Answers, with denominators: which publishable files exist only
locally, only on the remote, or differ by content hash -- and, for
differing/local-only files, which files and proof cards the atlas
impact graph says must be re-checked (reverse reachability over the
typed D1-D4 edges, same semantics as ``code_atlas.impact``).

Evidence rule (the point of this layer): a remote state is claimed
only from a *readback* manifest -- a complete remote tree traversal
at a named commit, with the branch head re-checked after traversal.
A hand-written, partial, or stale manifest still produces a diff,
but labelled ``unverified-remote-manifest`` with verdict
``unknown``: an empty diff against unverified evidence is never
reported as "matches GitHub".  This tool never pushes; publishing
stays with ``publish_corrections.py`` and its evidence gate, which
runs this layer's tests.

Remote manifest schema (``mizan-atlas-remote-manifest/v1``)::

    {
      "schema": "mizan-atlas-remote-manifest/v1",
      "source": "github-connector-tree-read",
      "owner": "...", "repo": "...", "branch": "main",
      "commit_sha": "<40 hex>",
      "read_at": "<ISO-8601>",
      "readback": {"complete_tree": true, "head_rechecked": true,
                   "method": "..."},
      "files": {"path": {"git_blob_sha": "<40 hex>",
                         "sha256": "<64 hex, optional>",
                         "bytes": 123}}
    }

``--fetch-remote`` builds such a manifest through the GitHub
connector read tools (head -> whole-tree traversal -> head again;
a moved head aborts).  Without it, ``--remote-manifest`` reads a
saved manifest and grades its evidence as above.

Exit codes: 0 verified match, 3 verified difference,
4 unknown (unverified remote evidence), 2 usage/structural error.
``--require-match`` collapses 3/4 to a single gate failure (1)
for upload pipelines.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

SCHEMA = "mizan-atlas-remote-diff/v1"
REMOTE_SCHEMA = "mizan-atlas-remote-manifest/v1"
READBACK_SOURCES = {"github-connector-tree-read",
                    "github-connector-readback"}

# Same publishable-manifest definition as publish_corrections.py, so
# the atlas diff and the upload gate count the same denominator.
# Exclusions are reported, never silent: the deliberately excluded
# workflow file is local-only by connector limitation, and saying so
# is part of the answer.
EXCLUDED_DIRS = {"target", "target-tmp", "__pycache__", ".olean-out",
                 ".git"}
EXCLUDED_PREFIXES = ("tools/code-atlas/out/",)
EXCLUDED_FILES = {".github/workflows/release.yml"}
_HEX40 = re.compile(r"^[0-9a-f]{40}$")
_HEX64 = re.compile(r"^[0-9a-f]{64}$")


class DiffError(ValueError):
    """Structural problem: fail loudly, never guess a verdict."""


def git_blob_sha(data: bytes) -> str:
    return hashlib.sha1(
        b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def _exclusion_reason(rel: str) -> str | None:
    if rel in EXCLUDED_FILES:
        return "deliberate exclusion (connector cannot write it)"
    if rel.startswith(EXCLUDED_PREFIXES):
        return "generated atlas output"
    name = rel.rsplit("/", 1)[-1]
    if name.endswith(".muse-github-snapshot-sync.json") or \
            ".muse-github-snapshot-sync.json.tmp-" in name:
        return "connector sync record"
    if name.endswith((".pyc", ".rs.bk")):
        return "build/editor residue"
    return None


def local_manifest(root: Path) -> dict:
    """Hash every publishable local file. Symlinks are refused:
    following one once wrote through an isolation boundary here
    (incident registry, 2026-12-20), and a manifest that silently
    hashes a target outside the tree is not a manifest of the tree.
    """
    root = Path(root)
    if not root.is_dir():
        raise DiffError(f"local root is not a directory: {root}")
    files, excluded = {}, []
    for dirpath, dirnames, filenames in os.walk(root):
        kept = []
        for name in sorted(dirnames):
            full = Path(dirpath) / name
            rel = full.relative_to(root).as_posix()
            if full.is_symlink():
                raise DiffError(f"symlinked directory in tree: {rel}")
            if name in EXCLUDED_DIRS:
                excluded.append({"path": rel + "/",
                                 "reason": "excluded directory"})
            else:
                kept.append(name)
        dirnames[:] = kept
        for name in sorted(filenames):
            full = Path(dirpath) / name
            rel = full.relative_to(root).as_posix()
            if full.is_symlink():
                raise DiffError(f"symlinked file in tree: {rel}")
            reason = _exclusion_reason(rel)
            if reason:
                excluded.append({"path": rel, "reason": reason})
                continue
            data = full.read_bytes()
            files[rel] = {
                "sha256": hashlib.sha256(data).hexdigest(),
                "git_blob_sha": git_blob_sha(data),
                "bytes": len(data),
            }
    return {"files": dict(sorted(files.items())),
            "excluded": sorted(excluded, key=lambda e: e["path"])}


def _check_rel_path(rel) -> str:
    if not isinstance(rel, str) or not rel or rel.startswith("/") \
            or "\\" in rel or "\0" in rel:
        raise DiffError(f"bad remote path: {rel!r}")
    parts = rel.split("/")
    if any(p in ("", ".", "..") for p in parts):
        raise DiffError(f"bad remote path: {rel!r}")
    return rel


def validate_remote_manifest(doc) -> dict:
    """Normalise a remote manifest and grade its evidence.

    Structural defects (bad paths/hashes/types) raise.  Missing
    readback evidence does not raise: it downgrades the claim to
    unverified, with every reason named.
    """
    if not isinstance(doc, dict):
        raise DiffError("remote manifest is not a JSON object")
    raw_files = doc.get("files")
    if not isinstance(raw_files, dict):
        raise DiffError("remote manifest has no 'files' object")
    files = {}
    for rel, entry in raw_files.items():
        _check_rel_path(rel)
        if isinstance(entry, str):
            entry = {"git_blob_sha": entry}
        if not isinstance(entry, dict):
            raise DiffError(f"remote entry for {rel!r} is not an object")
        blob = entry.get("git_blob_sha")
        if not isinstance(blob, str) or not _HEX40.match(blob):
            raise DiffError(
                f"remote entry for {rel!r}: git_blob_sha must be "
                "40 lowercase hex")
        normalised = {"git_blob_sha": blob}
        sha256 = entry.get("sha256")
        if sha256 is not None:
            if not isinstance(sha256, str) or not _HEX64.match(sha256):
                raise DiffError(
                    f"remote entry for {rel!r}: sha256 must be "
                    "64 lowercase hex")
            normalised["sha256"] = sha256
        size = entry.get("bytes")
        if size is not None:
            if not isinstance(size, int) or isinstance(size, bool) \
                    or size < 0:
                raise DiffError(
                    f"remote entry for {rel!r}: bytes must be a "
                    "non-negative integer")
            normalised["bytes"] = size
        files[rel] = normalised

    reasons = []
    if doc.get("schema") != REMOTE_SCHEMA:
        reasons.append(f"schema is not {REMOTE_SCHEMA}")
    if doc.get("source") not in READBACK_SOURCES:
        reasons.append("source is not a connector tree read/readback")
    for field in ("owner", "repo", "branch"):
        if not isinstance(doc.get(field), str) or not doc[field]:
            reasons.append(f"{field} missing")
    commit = doc.get("commit_sha")
    if not isinstance(commit, str) or not _HEX40.match(commit or ""):
        reasons.append("commit_sha is not a 40-hex commit id")
    read_at = doc.get("read_at")
    try:
        datetime.fromisoformat(str(read_at).replace("Z", "+00:00"))
    except (ValueError, TypeError):
        reasons.append("read_at is not an ISO-8601 timestamp")
    readback = doc.get("readback")
    if not isinstance(readback, dict):
        reasons.append("no readback record")
    else:
        if readback.get("complete_tree") is not True:
            reasons.append("readback does not attest a complete tree")
        if readback.get("head_rechecked") is not True:
            reasons.append("branch head was not re-checked after "
                           "traversal")
    claim = "remote-readback" if not reasons else \
        "unverified-remote-manifest"
    return {
        "files": dict(sorted(files.items())),
        "claim_level": claim,
        "evidence_reasons": reasons,
        "owner": doc.get("owner"), "repo": doc.get("repo"),
        "branch": doc.get("branch"), "commit_sha": commit,
        "read_at": read_at, "source": doc.get("source"),
    }


def compare_manifests(local_files: dict, remote_files: dict) -> dict:
    identical, local_only, remote_only, differing = [], [], [], []
    for rel in sorted(set(local_files) | set(remote_files)):
        local, remote = local_files.get(rel), remote_files.get(rel)
        if remote is None:
            local_only.append(rel)
            continue
        if local is None:
            remote_only.append(rel)
            continue
        same_blob = local["git_blob_sha"] == remote["git_blob_sha"]
        if "sha256" in remote:
            same_sha = local["sha256"] == remote["sha256"]
            if same_blob != same_sha:
                raise DiffError(
                    f"inconsistent remote evidence for {rel!r}: "
                    "git blob and sha256 disagree about identity")
        if same_blob:
            identical.append(rel)
        else:
            differing.append({
                "path": rel,
                "local_git_blob_sha": local["git_blob_sha"],
                "remote_git_blob_sha": remote["git_blob_sha"],
                "local_sha256": local["sha256"],
                "remote_sha256": remote.get("sha256"),
                "local_bytes": local["bytes"],
                "remote_bytes": remote.get("bytes"),
            })
    return {"identical": identical, "local_only": local_only,
            "remote_only": remote_only, "differing": differing}


def impact_for_paths(atlas_data: dict, paths, depth: int = 2) -> dict:
    """Reverse reachability per path, exact-path starts.

    Mirrors code_atlas.impact semantics (same-unit expansion free:
    file <-> contained/defined items, proof card -> certified
    segment) but starts from the exact file/card node for each
    path instead of a substring query, so `scoring.rs` in two
    crates can never merge.  Paths with no atlas node (docs, data,
    config) are reported as not-in-atlas, not as zero impact.
    """
    if depth < 0:
        raise DiffError("depth must be >= 0")
    nodes = {n["id"]: n for n in atlas_data["nodes"]}
    by_path = defaultdict(list)
    for node in atlas_data["nodes"]:
        if node["kind"] in ("file", "proof_card"):
            by_path[node["path"]].append(node["id"])
    reverse = defaultdict(list)
    forward_expand = defaultdict(list)
    defining_file = defaultdict(list)
    for edge in atlas_data["edges"]:
        reverse[edge["dst"]].append(edge["src"])
        if edge["type"] in ("contains", "defines",
                            "certifies_segment"):
            forward_expand[edge["src"]].append(edge["dst"])
            if edge["type"] in ("contains", "defines"):
                defining_file[edge["dst"]].append(edge["src"])

    def expand(unit_ids, dist, seen):
        stack = list(unit_ids)
        while stack:
            node = stack.pop()
            if node in seen and seen[node] <= dist:
                continue
            seen[node] = dist
            kind = nodes.get(node, {}).get("kind")
            if kind in ("file", "proof_card"):
                stack.extend(forward_expand[node])
            elif kind not in ("crate", None):
                stack.extend(defining_file[node])

    result = {}
    for path in paths:
        starts = by_path.get(path, [])
        if not starts:
            result[path] = {"in_atlas": False,
                            "note": "no atlas file/proof-card node; "
                                    "impact not computed, not zero"}
            continue
        seen: dict = {}
        expand(starts, 0, seen)
        frontier = list(seen)
        for dist in range(1, depth + 1):
            reached = [nxt for node in frontier
                       for nxt in reverse[node] if nxt not in seen]
            if not reached:
                break
            before = set(seen)
            expand(reached, dist, seen)
            frontier = [n for n in seen if n not in before]
        files, cards = {}, {}
        for node_id, dist in seen.items():
            node = nodes.get(node_id)
            if node is None or node_id in starts:
                continue
            if node["kind"] == "file":
                files[node["path"]] = min(
                    dist, files.get(node["path"], dist))
            elif node["kind"] == "proof_card":
                cards[node["path"]] = min(
                    dist, cards.get(node["path"], dist))
        result[path] = {
            "in_atlas": True,
            "depth": depth,
            "impact_files": sorted(files),
            "impact_proof_cards": sorted(cards),
            "impact_file_count": len(files),
            "impact_proof_card_count": len(cards),
            "impact_nodes": len(seen),
        }
    return result


def build_report(root: Path, remote_doc, atlas_data=None,
                 depth: int = 2) -> dict:
    local = local_manifest(root)
    remote = validate_remote_manifest(remote_doc)
    diff = compare_manifests(local["files"], remote["files"])
    verified = remote["claim_level"] == "remote-readback"
    n_diff = (len(diff["differing"]) + len(diff["local_only"])
              + len(diff["remote_only"]))
    if not verified:
        verdict, matches = "unknown-unverified-remote-manifest", None
    elif n_diff == 0:
        verdict, matches = "matches-remote-readback", True
    else:
        verdict, matches = "differs-from-remote-readback", False

    impact = {}
    if atlas_data is not None:
        wanted = [d["path"] for d in diff["differing"]] \
            + list(diff["local_only"])
        impact = impact_for_paths(atlas_data, wanted, depth)
    for entry in diff["differing"]:
        entry["impact"] = impact.get(
            entry["path"],
            {"in_atlas": None, "note": "impact not requested"})
    local_only = [{"path": rel,
                   "impact": impact.get(
                       rel, {"in_atlas": None,
                             "note": "impact not requested"})}
                  for rel in diff["local_only"]]
    all_cards = sorted({card for info in impact.values()
                        for card in info.get("impact_proof_cards", [])})
    all_files = sorted({f for info in impact.values()
                        for f in info.get("impact_files", [])})
    return {
        "schema": SCHEMA,
        "verdict": verdict,
        "matches_remote": matches,
        "claim_level": remote["claim_level"],
        "evidence_reasons": remote["evidence_reasons"],
        "remote": {k: remote[k] for k in
                   ("owner", "repo", "branch", "commit_sha",
                    "read_at", "source")},
        "counts": {
            "local_files": len(local["files"]),
            "remote_files": len(remote["files"]),
            "identical": len(diff["identical"]),
            "differing": len(diff["differing"]),
            "local_only": len(diff["local_only"]),
            "remote_only": len(diff["remote_only"]),
            "excluded_local": len(local["excluded"]),
        },
        "differing": diff["differing"],
        "local_only": local_only,
        "remote_only": diff["remote_only"],
        "excluded_local": local["excluded"],
        "impact_union": {
            "depth": depth if atlas_data is not None else None,
            "files": all_files,
            "proof_cards": all_cards,
            "file_count": len(all_files),
            "proof_card_count": len(all_cards),
        },
        "limits": [
            "remote state is claimed only at claim_level "
            "remote-readback (complete tree at a named commit, "
            "head re-checked); anything else is unknown",
            "impact is conservative reverse reachability over "
            "atlas D1-D4 edges at the stated depth, not an exact "
            "symbol blast radius",
            "remote-only files have no local atlas node; their "
            "impact is not computed here",
            "hash equality proves byte identity, not that either "
            "side is correct, proven, or safe to publish",
        ],
    }


def fetch_remote_manifest(owner: str, repo: str, branch: str,
                          reader=None) -> dict:
    """Complete remote tree via connector read tools.

    ``reader(tool, arguments)`` returns parsed JSON; the default is
    publish_corrections.connector_read.  Head is read before and
    after traversal; a moved head aborts instead of mixing trees.
    """
    if reader is None:
        import publish_corrections
        reader = publish_corrections.connector_read

    def head() -> str:
        commits = reader("list_commits",
                         {"owner": owner, "repo": repo,
                          "sha": branch, "perPage": 1})
        if not commits:
            raise DiffError("remote branch has no commits")
        return commits[0]["sha"]

    commit = head()
    files, stack = {}, [""]
    while stack:
        directory = stack.pop()
        entries = reader("get_file_contents",
                         {"owner": owner, "repo": repo,
                          "path": directory, "ref": commit})
        if not isinstance(entries, list):
            raise DiffError(
                f"remote listing for {directory!r} is not a directory")
        for entry in entries:
            if entry["type"] == "dir":
                stack.append(entry["path"])
            elif entry["type"] == "file":
                files[_check_rel_path(entry["path"])] = {
                    "git_blob_sha": entry["sha"]}
            else:
                raise DiffError(
                    f"unsupported remote entry {entry['path']}: "
                    f"{entry['type']}")
    if head() != commit:
        raise DiffError("remote head moved during traversal; "
                        "rerun to read one consistent tree")
    return {
        "schema": REMOTE_SCHEMA,
        "source": "github-connector-tree-read",
        "owner": owner, "repo": repo, "branch": branch,
        "commit_sha": commit,
        "read_at": datetime.now(timezone.utc).isoformat(),
        "readback": {
            "complete_tree": True,
            "head_rechecked": True,
            "method": "connector get_file_contents traversal at "
                      "commit, list_commits head before and after",
        },
        "files": dict(sorted(files.items())),
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Atlas local-vs-remote manifest diff with "
                    "impact/proof-card reachability")
    parser.add_argument("--root", default=".",
                        help="local publishable tree root")
    parser.add_argument("--remote-manifest",
                        help="saved remote manifest JSON")
    parser.add_argument("--fetch-remote", action="store_true",
                        help="read the whole remote tree through "
                             "the GitHub connector now")
    parser.add_argument("--owner", default="mohamed0007hmmsa-blip")
    parser.add_argument("--repo", default="mizan")
    parser.add_argument("--branch", default="main")
    parser.add_argument("--write-remote-manifest",
                        help="with --fetch-remote, save the readback "
                             "manifest here for later diffs")
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--no-impact", action="store_true",
                        help="manifest diff only; do not build the "
                             "atlas graph")
    parser.add_argument("--config", help="code-atlas.toml path")
    parser.add_argument("--scip", help="rust-analyzer SCIP index")
    parser.add_argument("--require-match", action="store_true",
                        help="exit 1 unless verified match (gate)")
    args = parser.parse_args(argv)
    try:
        if bool(args.remote_manifest) == bool(args.fetch_remote):
            raise DiffError("give exactly one of --remote-manifest "
                            "or --fetch-remote")
        if args.fetch_remote:
            remote_doc = fetch_remote_manifest(
                args.owner, args.repo, args.branch)
            if args.write_remote_manifest:
                Path(args.write_remote_manifest).write_text(
                    json.dumps(remote_doc, indent=1, sort_keys=True))
        else:
            remote_doc = json.loads(
                Path(args.remote_manifest).read_text())
        atlas_data = None
        if not args.no_impact:
            import code_atlas
            root = Path(args.root)
            out = root / "tools/code-atlas/out"
            scip = args.scip or (
                str(out / "index.scip")
                if (out / "index.scip").exists() else None)
            atlas_data = code_atlas.build_cached(
                root, scip, out, config=args.config)
        report = build_report(Path(args.root), remote_doc,
                              atlas_data, args.depth)
    except (DiffError, OSError, json.JSONDecodeError) as exc:
        print(f"atlas_remote_diff: STOP: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(report, ensure_ascii=False, indent=1))
    if report["matches_remote"] is True:
        return 0
    if args.require_match:
        return 1
    return 3 if report["matches_remote"] is False else 4


if __name__ == "__main__":
    sys.exit(main())
