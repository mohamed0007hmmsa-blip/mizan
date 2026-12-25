#!/usr/bin/env python3
"""Turnkey Atlas reproduction runner (C25).

For an independent party with only the sealed bundle: verify the
SHA-256 manifest, run the unit tests in a clean environment, and
compile both Lean proof files, emitting one JSON report with exact
denominators.  Internal runs of this script are NOT external
reproduction; C25 closes only when a party outside the project
runs it and reports the output (see REPRODUCE.md).

Usage (from the bundle root, layout preserved):
    python3 tools/code-atlas/reproduce_atlas.py \
        --manifest MANIFEST.sha256.json --report report.json
    python3 tools/code-atlas/reproduce_atlas.py --write-manifest \
        MANIFEST.sha256.json
Exit 0 iff every required check passes; a missing Lean toolchain
is reported as incomplete, never as a pass.
"""
import argparse, hashlib, json, os, pathlib, re, shutil, subprocess
import sys, tempfile

BUNDLE_FILES = [
    "tools/code_atlas.py",
    "tools/test_code_atlas.py",
    "tools/check_premise_registry.py",
    "tools/code-atlas/CodeAtlasProofs.lean",
    "tools/code-atlas/AtlasCriteriaProofs.lean",
    "tools/code-atlas/ATLAS_QUALIFICATION.md",
    "tools/code-atlas/REPRODUCE.md",
    "tools/code-atlas/reproduce_atlas.py",
]
LEAN_FILES = ["tools/code-atlas/AtlasCriteriaProofs.lean",
              "tools/code-atlas/CodeAtlasProofs.lean"]


def sha256(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def write_manifest(root, out):
    manifest = {rel: sha256(root / rel) for rel in BUNDLE_FILES}
    pathlib.Path(out).write_text(
        json.dumps(manifest, indent=1, sort_keys=True) + "\n")
    return manifest


def verify_manifest(root, manifest_path):
    """Per-file verdicts; malformed manifest is a declared error."""
    try:
        manifest = json.loads(pathlib.Path(manifest_path).read_text())
    except (OSError, ValueError) as exc:
        return {"ok": False, "error": f"manifest unreadable: {exc}",
                "files": {}}
    if not isinstance(manifest, dict) or not manifest:
        return {"ok": False, "error": "manifest is not a non-empty "
                "object", "files": {}}
    files = {}
    for rel, want in sorted(manifest.items()):
        path = root / rel
        if not isinstance(want, str) or \
                not re.fullmatch(r"[0-9a-f]{64}", want):
            files[rel] = "malformed_hash"
        elif not path.is_file():
            files[rel] = "missing"
        elif sha256(path) != want:
            files[rel] = "mismatch"
        else:
            files[rel] = "ok"
    missing_entries = [rel for rel in BUNDLE_FILES
                       if rel not in manifest]
    ok = all(v == "ok" for v in files.values()) \
        and not missing_entries
    return {"ok": ok, "files": files,
            "missing_entries": missing_entries,
            "verified": sum(1 for v in files.values() if v == "ok"),
            "total": len(files)}


def find_lean():
    found = shutil.which("lean")
    if found:
        return found
    candidate = (pathlib.Path.home() / ".elan" / "toolchains" /
                 "leanprover--lean4---v4.36.0" / "bin" / "lean")
    return str(candidate) if candidate.is_file() else None


def run(root, manifest_path=None, skip_lean=False):
    report = {"bundle_files": BUNDLE_FILES, "external": None,
              "note": "runner cannot certify its own externality; "
                      "the reporting party declares it"}
    ok = True
    if manifest_path:
        report["manifest"] = verify_manifest(root, manifest_path)
        ok = ok and report["manifest"]["ok"]
    with tempfile.TemporaryDirectory() as home:
        env = {"PATH": os.environ.get("PATH", ""), "HOME": home,
               "PYTHONHASHSEED": "98765"}
        proc = subprocess.run(
            [sys.executable, "-I",
             str(root / "tools/test_code_atlas.py")],
            capture_output=True, text=True, env=env, timeout=900)
    text = proc.stdout + proc.stderr
    ran = re.search(r"^Ran (\d+) tests", text, re.M)
    report["tests"] = {
        "ran": int(ran.group(1)) if ran else 0,
        "ok": proc.returncode == 0 and "\nOK" in text,
        "exit": proc.returncode}
    ok = ok and report["tests"]["ok"]
    if skip_lean:
        report["lean"] = {"skipped": True, "ok": False,
                          "note": "declared skip; incomplete"}
        ok = False
    else:
        lean = find_lean()
        if not lean:
            report["lean"] = {"ok": False,
                              "error": "lean toolchain not found; "
                                       "incomplete, not a pass"}
            ok = False
        else:
            report["lean"] = {}
            for rel in LEAN_FILES:
                proc = subprocess.run(
                    [lean, str(root / rel)], capture_output=True,
                    text=True, timeout=900)
                out = proc.stdout + proc.stderr
                entry = {"exit": proc.returncode,
                         "axiom_prints": out.count("axioms"),
                         "sorryAx": out.count("sorryAx")}
                entry["ok"] = entry["exit"] == 0 \
                    and entry["sorryAx"] == 0 \
                    and entry["axiom_prints"] > 0
                report["lean"][rel] = entry
                ok = ok and entry["ok"]
    report["ok"] = bool(ok)
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=str(
        pathlib.Path(__file__).resolve().parents[2]),
        help="bundle root (default: two levels above this script)")
    parser.add_argument("--manifest")
    parser.add_argument("--write-manifest")
    parser.add_argument("--verify-only", action="store_true",
                        help="verify manifest only, run nothing")
    parser.add_argument("--skip-lean", action="store_true")
    parser.add_argument("--report")
    args = parser.parse_args(argv)
    root = pathlib.Path(args.root)
    if args.write_manifest:
        manifest = write_manifest(root, args.write_manifest)
        print(json.dumps({"wrote": args.write_manifest,
                          "files": len(manifest)}, indent=1))
        return 0
    if args.verify_only:
        if not args.manifest:
            parser.error("--verify-only needs --manifest")
        result = verify_manifest(root, args.manifest)
        print(json.dumps(result, indent=1))
        return 0 if result["ok"] else 1
    report = run(root, args.manifest, args.skip_lean)
    print(json.dumps(report, indent=1))
    if args.report:
        pathlib.Path(args.report).write_text(
            json.dumps(report, indent=1) + "\n")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
