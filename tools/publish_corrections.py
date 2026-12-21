#!/usr/bin/env python3
"""Publish verified corrections to GitHub without a blind push.

Standing rule (Mohamed, 2026-12-20): when a team finishes an improvement,
its proven/tested improvement is uploaded automatically through a safe
mechanism; assumptions are never uploaded as if they were results.
Everything is measured by the Lean 4 ruler.  This tool is that mechanism.
One run:

1. Builds the publication manifest (every publishable file, with deliberate
   exclusions named below).
2. Validates the evidence packet (``--evidence``): the improvement's basis
   must be proven/tested/measured/refuted claims, proven claims must cite
   Lean theorems covered by ``#print axioms``, and assumptions/hypotheses
   must be labelled in published files and never claimed as proven.
3. Freezes the manifest by content hash and runs the full local gate --
   Rust, tests, equivalence, proof-map, organization, Code Atlas, this
   tool's tests, Lean count and full Lean build -- on a frozen copy, so
   concurrent edits cannot change what was verified.  Gates cannot be
   skipped for an automatic upload.
4. Aborts if the live tree changed while the gate ran, and pushes from the
   frozen copy, never from the live tree.
5. Reads the remote branch head and the whole remote tree through the
   GitHub connector and compares blob hashes file by file; the evidence
   packet must cover every differing/missing file.
6. Pushes only differing/missing files, in bounded chunks, after
   re-checking that the remote head has not moved.
7. Records the confirmed commit in the adjacent sync record atomically.
8. Reads the whole remote tree back and requires an exact match.
9. Polls GitHub Actions for the exact pushed commit; anything other than
   a successful conclusion is reported as failure, never as green.

Any failed evidence check or gate, remote divergence, extra remote file,
secret-pattern hit, stale-claim hit, non-UTF-8 file, or changed live
tree stops the run
before any write.
The connector write itself still asks for its normal approval; this tool
never bypasses that, and it never invents a commit SHA: the sync record is
advanced only from the provider-confirmed push result.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import publish_evidence

OWNER = "mohamed0007hmmsa-blip"
REPO = "mizan"
BRANCH = "main"
GITHUB_CLI = "/opt/hatch/bin/github"

EXCLUDED_DIRS = {"target", "target-tmp", "__pycache__", ".olean-out", ".git"}
EXCLUDED_PREFIXES = ("tools/code-atlas/out/",)
# The GitHub connector cannot write workflow files.  This file is a named,
# deliberate exclusion: it stays local, and the docs must not claim the
# release archives it would build are published.
EXCLUDED_FILES = {".github/workflows/release.yml"}
# Incident 2026-12-21 (push-chunk-mcp-body-limit): this cap was
# 14 MiB on the mistaken belief that the connector CLI's 16 MiB bound
# was the operative limit.  It is not: push-files sends the chunk as
# one MCP request body, whose limit is far smaller, and a single
# 6,672,684-byte chunk (98 files) was rejected with HTTP 413 before
# anything was written.  512 KiB of raw file bytes per chunk keeps
# the JSON-escaped body comfortably below the measured failure; a
# single file larger than the cap still goes alone (see
# chunk_push_paths), so oversize files are never split or dropped.
MAX_PUSH_BYTES = 512 * 1024
MAX_PUSH_FILES = 400

# Incident 2026-12-20: the README/docs audit corrected the root docs but
# missed the same stale dependency claim in nine crate READMEs, Cargo
# comments, and the proptest header, so the uploaded tree still said
# "sole external crate" after the correction was reported complete.
# These exact refuted wordings now stop every publish, wherever they
# reappear in the manifest (whitespace-normalised, so line wrapping
# cannot hide them).  The scanner and its test are exempt because they
# must name the patterns.
STALE_CLAIM_PATTERNS = [
    ("sole-external-crate", re.compile(r"sole external crate", re.I)),
    ("sole-external-dependency-ar", re.compile("الاعتماد الخارجي الوحيد")),
    ("proptest-version-as-requirement",
     re.compile(r"proptest 1\.12\.0 \(MIT OR Apache-2\.0", re.I)),
    ("cargo-lock-pinned-claim",
     re.compile(r"(?:exact|resolved) version (?:# |//! )?pinned in (?:the )?"
                r"(?:workspace )?`?Cargo\.lock", re.I)),
    ("proptest-dual-licensed-wording",
     re.compile(r"dual-licensed MIT OR Apache-2\.0", re.I)),
]
STALE_CLAIM_EXEMPT = {
    "tools/publish_corrections.py",
    "tools/test_publish_corrections.py",
    "tools/audit_claims.py",
    "tools/test_audit_claims.py",
}

SECRET_PATTERNS = [
    re.compile(r"sk-[A-Za-z0-9]{20,}"),
    re.compile(r"ghp_[A-Za-z0-9]{20,}"),
    re.compile(r"github_pat_[A-Za-z0-9_]{20,}"),
    re.compile(r"AKIA[0-9A-Z]{16}"),
    re.compile(r"-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----"),
]


def fail(message: str) -> "SystemExit":
    print(f"publish_corrections: STOP: {message}", file=sys.stderr)
    return SystemExit(2)


def manifest_paths(source: Path) -> list[str]:
    paths: list[str] = []
    for dirpath, dirnames, filenames in os.walk(source):
        dirnames[:] = sorted(d for d in dirnames if d not in EXCLUDED_DIRS)
        for name in sorted(filenames):
            rel = (Path(dirpath) / name).relative_to(source).as_posix()
            if rel in EXCLUDED_FILES:
                continue
            if rel.startswith(EXCLUDED_PREFIXES):
                continue
            if name.endswith(".muse-github-snapshot-sync.json"):
                continue
            if ".muse-github-snapshot-sync.json.tmp-" in name:
                continue
            if name.endswith((".pyc", ".rs.bk")):
                continue
            paths.append(rel)
    return sorted(paths)


def git_blob_sha(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_manifest(source: Path, paths: list[str]) -> dict[str, bytes]:
    contents: dict[str, bytes] = {}
    for rel in paths:
        data = (source / rel).read_bytes()
        try:
            data.decode("utf-8")
        except UnicodeDecodeError:
            raise fail(f"non-UTF-8 file in manifest: {rel}")
        contents[rel] = data
    return contents


def secret_scan(contents: dict[str, bytes]) -> list[str]:
    hits = []
    for rel, data in contents.items():
        text = data.decode("utf-8", errors="ignore")
        for pattern in SECRET_PATTERNS:
            if pattern.search(text):
                hits.append(rel)
                break
    return hits


def stale_claim_scan(contents: dict[str, bytes]) -> list[str]:
    hits = []
    for rel, data in contents.items():
        if rel in STALE_CLAIM_EXEMPT:
            continue
        text = " ".join(data.decode("utf-8", errors="ignore").split())
        for name, pattern in STALE_CLAIM_PATTERNS:
            if pattern.search(text):
                hits.append(f"{rel}: {name}")
    return hits


def run(cmd: list[str], cwd: Path, env: dict[str, str]) -> None:
    print("+", " ".join(cmd), flush=True)
    proc = subprocess.run(cmd, cwd=cwd, env=env)
    if proc.returncode != 0:
        raise fail(f"gate failed ({proc.returncode}): {' '.join(cmd)}")


def gate_env() -> dict[str, str]:
    env = dict(os.environ)
    home = Path.home()
    extra = [
        home / "workspace" / ".cargo" / "bin",
        home / ".elan" / "bin",
    ]
    env["PATH"] = os.pathsep.join([str(p) for p in extra] + [env.get("PATH", "")])
    env.setdefault("RUSTUP_HOME", str(home / "workspace" / ".rustup"))
    env.setdefault("CARGO_HOME", str(home / "workspace" / ".cargo"))
    env["RUSTDOCFLAGS"] = "-D warnings"
    return env


def run_gates(stage: Path, full: bool) -> None:
    env = gate_env()
    cargo = shutil.which("cargo", path=env["PATH"]) or "cargo"
    run([cargo, "fmt", "--check"], stage, env)
    run([cargo, "clippy", "--all-targets", "--locked", "--", "-D", "warnings"], stage, env)
    run([cargo, "test", "--workspace", "--locked"], stage, env)
    run([cargo, "doc", "--no-deps", "--locked"], stage, env)
    run([sys.executable, "tools/check_proof_map.py"], stage, env)
    run([sys.executable, "tools/check_organization.py"], stage, env)
    run([sys.executable, "tools/test_code_atlas.py"], stage, env)
    # Atlas local-vs-remote diff layer: its evidence rule (no remote
    # claim without a complete-tree readback manifest) is part of
    # the upload gate, so a regression there blocks publishing.
    run([sys.executable, "tools/test_atlas_remote_diff.py"], stage, env)
    run([sys.executable, "tools/test_publish_corrections.py"], stage, env)
    run([sys.executable, "tools/test_integrity_seal.py"], stage, env)
    # Post-seal local rounds (2026-12-21): their tests are part of
    # the gate so packet claims about them rerun on the frozen tree.
    run([sys.executable, "tools/test_bayes_calibration_check.py"], stage, env)
    run([sys.executable, "tools/test_difficulty_calibration.py"], stage, env)
    # The reproduction harness drives target/release/symbol-engine;
    # build it in the frozen stage, never borrow the live tree copy.
    run([cargo, "build", "--release", "--locked", "-p", "engine-cli"],
        stage, env)
    run([sys.executable, "tools/test_independent_reproduction.py"], stage, env)
    run([sys.executable, "tools/test_k_remaining_local_audit.py"], stage, env)
    # Distort seed-policy round (2026-12-21): worked-example collision
    # fix and recorded seed-advance policy rerun on the frozen tree.
    run([sys.executable, "runs/test_distort_ladder_seed_policy.py"], stage, env)
    # Comprehensive claim audit (Mohamed's protocol, 2026-12-20):
    # every manifest file line by line; statistic/dependency/licence
    # claims must match facts computed from the code, refuted wordings
    # and unqualified absolute claims block.  A local/remote diff
    # alone never declares a correction complete.
    run([sys.executable, "tools/test_incident_protocol.py"], stage, env)
    run([sys.executable, "tools/incident_protocol.py", "--check-registry"], stage, env)
    run([sys.executable, "tools/test_audit_claims.py"], stage, env)
    run([sys.executable, "tools/audit_claims.py"], stage, env)
    run(["sh", "lean/count.sh"], stage, env)
    run(["sh", "lean/build.sh"], stage, env)
    # Equivalence is part of the proven/tested gate, not an optional extra:
    # an automatic upload may not skip it (``full`` is accepted only for
    # command-line compatibility and no longer changes the gate).
    # The equivalence scripts invoke ./target/debug/symbol-engine, so the
    # binary and examples must exist in the stage (or its shared target).
    run([cargo, "build", "--all-targets", "--locked"], stage, env)
    for script in (
        "equivalence.py",
        "equivalence_new.py",
        "equivalence_legacy.py",
        "equivalence_axes.py",
    ):
        run([sys.executable, script], stage, env)


def connector_read(tool: str, arguments: dict) -> object:
    proc = subprocess.run(
        [
            GITHUB_CLI,
            "call-read-tool",
            "--name",
            tool,
            "--arguments-json",
            json.dumps(arguments),
        ],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise fail(f"connector read {tool} failed: {proc.stderr.strip()[:500]}")
    payload = json.loads(proc.stdout)
    if not payload.get("ok"):
        raise fail(f"connector read {tool} not ok: {proc.stdout[:500]}")
    texts = [
        item["text"]
        for item in payload["result"]["content"]
        if item.get("type") == "text"
    ]
    if not texts:
        raise fail(f"connector read {tool} returned no text")
    return json.loads(texts[0])


def remote_head() -> str:
    commits = connector_read(
        "list_commits",
        {"owner": OWNER, "repo": REPO, "sha": BRANCH, "perPage": 1},
    )
    if not commits:
        raise fail("remote branch has no commits")
    return commits[0]["sha"]


def remote_tree(ref: str) -> dict[str, str]:
    """Whole remote tree as {path: blob_sha}, traversing directories."""
    tree: dict[str, str] = {}
    stack = [""]
    while stack:
        directory = stack.pop()
        entries = connector_read(
            "get_file_contents",
            {"owner": OWNER, "repo": REPO, "path": directory, "ref": ref},
        )
        if not isinstance(entries, list):
            raise fail(f"remote listing for {directory!r} is not a directory")
        for entry in entries:
            if entry["type"] == "dir":
                stack.append(entry["path"])
            elif entry["type"] == "file":
                tree[entry["path"]] = entry["sha"]
            else:
                raise fail(f"unsupported remote entry {entry['path']}: {entry['type']}")
    return tree


def compare(
    contents: dict[str, bytes], remote: dict[str, str]
) -> tuple[list[str], list[str], list[str]]:
    differing, missing = [], []
    for rel, data in contents.items():
        sha = remote.get(rel)
        if sha is None:
            missing.append(rel)
        elif sha != git_blob_sha(data):
            differing.append(rel)
    extra = sorted(set(remote) - set(contents))
    return sorted(differing), sorted(missing), extra


def chunk_push_paths(
    changed: list[str],
    contents: dict[str, bytes],
    max_bytes: int = MAX_PUSH_BYTES,
    max_files: int = MAX_PUSH_FILES,
) -> list[list[str]]:
    """Split changed paths into push chunks bounded by bytes and count.

    Every path appears exactly once, in input order.  A chunk's raw
    byte total never exceeds ``max_bytes`` unless the chunk is a
    single file larger than the cap, which goes alone rather than
    being split or dropped (incident push-chunk-mcp-body-limit,
    2026-12-21: one oversize MCP body was rejected with HTTP 413).
    """
    chunks: list[list[str]] = []
    chunk: list[str] = []
    chunk_bytes = 0
    for rel in changed:
        size = len(contents[rel])
        if chunk and (chunk_bytes + size > max_bytes
                      or len(chunk) >= max_files):
            chunks.append(chunk)
            chunk, chunk_bytes = [], 0
        chunk.append(rel)
        chunk_bytes += size
    if chunk:
        chunks.append(chunk)
    return chunks


def push_chunk(source: Path, paths: list[str], message: str) -> str:
    with tempfile.NamedTemporaryFile(delete=False) as handle:
        handle.write(b"\0".join(p.encode() for p in paths) + b"\0")
        paths_file = handle.name
    try:
        proc = subprocess.run(
            [
                GITHUB_CLI,
                "push-files",
                "--owner",
                OWNER,
                "--repo",
                REPO,
                "--branch",
                BRANCH,
                "--message",
                message,
                "--source-dir",
                str(source),
                "--paths-file",
                paths_file,
            ],
            capture_output=True,
            text=True,
        )
    finally:
        os.unlink(paths_file)
    print(proc.stdout.strip())
    if proc.returncode != 0:
        print(proc.stderr.strip(), file=sys.stderr)
        raise fail("push-files failed; sync record not advanced")
    match = re.search(r"\b[0-9a-f]{40}\b", proc.stdout)
    if not match:
        raise fail(
            "push result carried no confirmed commit SHA; "
            "reconcile remote state before retrying, sync record not advanced"
        )
    return match.group(0)


def append_sync_record(source: Path, commit_sha: str, paths: list[str]) -> None:
    record = Path(str(source) + ".muse-github-snapshot-sync.json")
    entries = []
    if record.exists():
        entries = json.loads(record.read_text(encoding="utf-8"))
    entries.append(
        {
            "owner": OWNER,
            "repo": REPO,
            "branch": BRANCH,
            "source_dir": str(source),
            "commit_sha": commit_sha,
            "paths": paths,
        }
    )
    tmp = Path(str(record) + f".tmp-{os.getpid()}")
    tmp.write_text(json.dumps(entries, indent=1), encoding="utf-8")
    os.replace(tmp, record)


def check_ci(commit_sha: str, timeout_s: int = 1800) -> str:
    """Poll the public Actions API for the exact commit. Returns a verdict."""
    url = (
        f"https://api.github.com/repos/{OWNER}/{REPO}/actions/runs"
        f"?head_sha={commit_sha}"
    )
    deadline = time.time() + timeout_s
    while True:
        request = urllib.request.Request(
            url, headers={"Accept": "application/vnd.github+json"}
        )
        with urllib.request.urlopen(request, timeout=30) as response:
            runs = json.load(response).get("workflow_runs", [])
        if runs:
            run0 = runs[0]
            if run0["status"] == "completed":
                return f"run #{run0['run_number']}: {run0['conclusion']}"
            state = f"run #{run0['run_number']}: {run0['status']}"
        else:
            state = "no run yet"
        if time.time() >= deadline:
            return f"pending after {timeout_s}s ({state})"
        print(f"CI {state}; waiting", flush=True)
        time.sleep(30)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", default=str(Path(__file__).resolve().parent.parent))
    parser.add_argument("--message", default="Publish verified corrections")
    parser.add_argument("--evidence",
                        help="evidence packet JSON inside the source tree; "
                             "required to publish (proven/tested basis, "
                             "labelled assumptions)")
    parser.add_argument("--check-only", action="store_true",
                        help="manifest, evidence, gates, and remote comparison; no push")
    parser.add_argument("--skip-gates", action="store_true",
                        help="rejected: automatic upload cannot skip the "
                             "Lean/test/equivalence gates")
    parser.add_argument("--full", action="store_true",
                        help="accepted for compatibility; the full gate, "
                             "including equivalence, always runs")
    parser.add_argument("--check-ci", action="store_true",
                        help="accepted for compatibility; CI for the exact "
                             "pushed commit is always checked")
    parser.add_argument("--no-check-ci", action="store_true",
                        help="rejected for publishing: CI must be checked "
                             "for the exact pushed commit")
    args = parser.parse_args()
    if args.skip_gates:
        raise fail("--skip-gates is not allowed: only proven/tested "
                   "improvements upload automatically, by the Lean 4 ruler")
    if args.no_check_ci and not args.check_only:
        raise fail("--no-check-ci is not allowed when publishing")
    if not args.evidence and not args.check_only:
        raise fail("--evidence is required to publish: name the proven/tested "
                   "basis and label every assumption")

    source = Path(args.source).resolve()
    stage_tmp: tempfile.TemporaryDirectory | None = None
    lock = Path(str(source) + ".publish.lock")
    try:
        fd = os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
    except FileExistsError:
        raise fail(f"another publish run holds {lock}; refusing to race it")
    try:
        os.write(fd, str(os.getpid()).encode())
        os.close(fd)

        paths = manifest_paths(source)
        contents = read_manifest(source, paths)
        total = sum(len(d) for d in contents.values())
        print(f"manifest: {len(paths)} files, {total} bytes")
        print(f"deliberate exclusions: {sorted(EXCLUDED_FILES)} "
              f"+ dirs {sorted(EXCLUDED_DIRS)} + prefixes {list(EXCLUDED_PREFIXES)}")
        hits = secret_scan(contents)
        if hits:
            raise fail(f"secret-pattern hits, resolve before publishing: {hits}")
        stale_hits = stale_claim_scan(contents)
        if stale_hits:
            raise fail(f"stale-claim hits, resolve before publishing: {stale_hits}")
        # Semantic/content verification before any write: the audit
        # inventories every manifest file and checks claims against
        # facts computed from the code.  Diff-match alone is not
        # completeness (incident 2026-12-20).
        import audit_claims
        audit_report = audit_claims.audit(contents)
        print(f"claim audit: {audit_report['files_scanned']} files, "
              f"{audit_report['lines_scanned']} lines, "
              f"{len(audit_report['historical_notes'])} historical notes, "
              f"{len(audit_report['blocking'])} blocking")
        if audit_report["blocking"]:
            raise fail("claim-audit blocking contradictions: "
                       + "; ".join(audit_report["blocking"][:20]))
        license_text = contents.get("LICENSE", b"").decode("utf-8", "ignore")
        if "Apache License" not in license_text:
            raise fail("LICENSE does not state the Apache License")

        evidence_summary = None
        if args.evidence:
            try:
                evidence_summary = publish_evidence.load_evidence(
                    source, args.evidence, contents)
            except publish_evidence.EvidenceError as error:
                raise fail(f"evidence gate: {error}")
            print(f"evidence gate: {evidence_summary['claims']} claims, "
                  f"basis {evidence_summary['basis_claim_ids']}, "
                  f"{evidence_summary['assumptions']} labelled assumptions")
        else:
            print("evidence gate: no packet supplied; check-only, not publishable")

        frozen = {rel: git_blob_sha(data) for rel, data in contents.items()}
        # Stage beside the source, not in /tmp: the gate builds the
        # workspace, and a small tmpfs fills mid-compile.  The frozen
        # stage is retained until after the push: what is uploaded is
        # byte-for-byte what the gate verified, never the live tree.
        stage_tmp = tempfile.TemporaryDirectory(
            prefix=".mizan-publish-stage-", dir=source.parent)
        stage = Path(stage_tmp.name)
        for rel, data in contents.items():
            target = stage / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        shared_target = os.environ.get("CARGO_TARGET_DIR")
        if shared_target:
            # Equivalence scripts invoke ./target/debug/symbol-engine.
            (stage / "target").symlink_to(
                Path(shared_target).resolve(), target_is_directory=True)
        run_gates(stage, args.full)
        # The live tree must still be exactly what the gate verified.
        live = read_manifest(source, manifest_paths(source))
        if {rel: git_blob_sha(d) for rel, d in live.items()} != frozen:
            raise fail("live tree changed while gates ran; rerun to refreeze")

        head = remote_head()
        print(f"remote head: {head}")
        differing, missing, extra = compare(contents, remote_tree(head))
        matched = len(contents) - len(differing) - len(missing)
        print(f"remote compare: matched {matched}/{len(contents)}, "
              f"differing {len(differing)}, missing {len(missing)}, extra {len(extra)}")
        for rel in differing + missing:
            print(f"  to publish: {rel}")
        for rel in extra:
            print(f"  extra remotely (snapshot push cannot delete): {rel}")
        if extra:
            raise fail("remote has files outside the manifest; reconcile explicitly")
        changed = differing + missing
        if evidence_summary is not None:
            try:
                publish_evidence.validate_changed_coverage(
                    evidence_summary, changed, args.evidence)
            except publish_evidence.EvidenceError as error:
                raise fail(f"evidence gate: {error}")
            print(f"evidence gate: packet covers all {len(changed)} changed files")
        if args.check_only:
            print("check-only: nothing pushed")
            return 0
        if not changed:
            print("already identical to remote; nothing to publish")
            return 0

        if remote_head() != head:
            raise fail("remote head moved during checks; rerun to reconcile")
        live = read_manifest(source, manifest_paths(source))
        if {rel: git_blob_sha(d) for rel, d in live.items()} != frozen:
            raise fail("live tree changed after gates; rerun to refreeze")

        chunks = chunk_push_paths(changed, contents)

        last_sha = head
        for index, chunk in enumerate(chunks, 1):
            message = args.message
            if len(chunks) > 1:
                message = f"{message} ({index}/{len(chunks)})"
            last_sha = push_chunk(stage, chunk, message)
            append_sync_record(source, last_sha, chunk)
            print(f"pushed chunk {index}/{len(chunks)}: {len(chunk)} files -> {last_sha}")

        differing, missing, extra = compare(contents, remote_tree(last_sha))
        matched = len(contents) - len(differing) - len(missing)
        print(f"readback: matched {matched}/{len(contents)}, "
              f"differing {len(differing)}, missing {len(missing)}, extra {len(extra)}")
        if differing or missing or extra:
            raise fail("readback is not exact; do not claim a matching upload")
        ci_verdict = check_ci(last_sha)
        print("CI:", ci_verdict)
        if not ci_verdict.endswith(": success"):
            raise fail(f"CI for exact pushed commit {last_sha} is "
                       f"{ci_verdict}; upload is not claimed successful")
        print(f"published exactly: {matched}/{len(contents)} at {last_sha}")
        return 0
    finally:
        if stage_tmp is not None:
            stage_tmp.cleanup()
        lock.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
