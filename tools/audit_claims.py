#!/usr/bin/env python3
"""Comprehensive claim audit: single source of truth + blocking scan.

Incident 2026-12-20 (Mohamed's protocol): local/remote file match proved
only that the copy was transferred, not that the correction was complete
-- the refuted "sole external crate" wording survived in files the docs
audit never opened.  This tool is the permanent answer:

1. It inventories EVERY publishable file (the publish manifest) line by
   line and classifies it (directory, extension).
2. It computes ground-truth facts FROM THE CODE (Rust/Lean file, line,
   theorem, function and inline-test counts; crate count; direct
   external dependencies from Cargo manifests; lockfile package count;
   licence) and emits them as the single source of truth
   (``--write-facts`` -> ``docs/FACTS.json``).  Documentation numbers are
   checked against these computed facts, never trusted as written.
3. It scans every line of every manifest file for:
   * refuted/stale wordings (dependency, licence, version claims);
   * numeric statistic claims that contradict the computed facts
     (current-facing files block; dated/historical records are reported
     separately, never silently passed and never rewritten);
   * unqualified absolute claims in current-facing files (proven
     general intelligence, ready downloads, implemented 3D/Blender,
     validated thinking similarity, ...).
4. Exit 0 only when there are zero blocking contradictions.  A publish
   may not be declared complete on a local/remote diff alone: the
   publish gate runs this audit on the frozen manifest before any
   write, and success additionally requires exact readback and CI.

Honest limit: this is a programmatic line-by-line scan of every file,
not a human semantic reading of every line.  It proves the checked
claim classes match the code; it does not prove every sentence in
211 Markdown files is true.  Coverage denominator is always printed.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from publish_corrections import manifest_paths, read_manifest  # noqa: E402

# Files that describe the project as it is now.  Absolute claims and
# statistic claims here must match the code today.
CURRENT_FACING = (
    re.compile(r"^README\.md$"),
    re.compile(r"^ARCHITECTURE\.md$"),
    re.compile(r"^ROADMAP\.md$"),
    re.compile(r"^CONTRIBUTING\.md$"),
    re.compile(r"^SECURITY\.md$"),
    re.compile(r"^Cargo\.toml$"),
    re.compile(r"^crates/[^/]+/(README\.md|Cargo\.toml)$"),
    re.compile(r"^crates/[^/]+/src/(lib|main)\.rs$"),
    re.compile(r"^docs/[^/]+\.md$"),
    re.compile(r"^proof-map/README\.md$"),
    re.compile(r"^lean/INDEX\.md$"),
    re.compile(r"^tools/code_atlas\.py$"),
)
# Dated records: numbers there describe their snapshot.  They are
# inventoried and reported, not blocked and not rewritten.
HISTORICAL_PREFIXES = ("research/", "runs/")
HISTORICAL_FILES = {"CHANGELOG.md"}
HISTORICAL_MARKERS = re.compile(
    r"historical|previously|at that time|snapshot|earlier|was then|"
    r"2026-12-(0\d|1\d)|then-current|pre-fix|before the fix|superseded",
    re.I,
)

# Refuted wordings: block anywhere in the manifest (the scanner and
# its tests are exempt because they must name the patterns).
STALE_PATTERNS = [
    ("sole-external-crate", re.compile(r"sole external crate", re.I)),
    ("sole-external-dependency", re.compile(r"sole external dependency", re.I)),
    ("only-external-crate-without-direct",
     re.compile(r"only external (crate|dependency)", re.I)),
    ("sole-external-dependency-ar", re.compile("الاعتماد الخارجي الوحيد")),
    ("proptest-version-as-requirement",
     re.compile(r"proptest 1\.12\.0 \(MIT OR Apache-2\.0", re.I)),
    ("cargo-lock-pinned-claim",
     re.compile(r"(?:exact|resolved) version (?:# |//! )?pinned in (?:the )?"
                r"(?:workspace )?`?Cargo\.lock", re.I)),
    ("dual-licensed-mizan",
     re.compile(r"dual-licensed MIT OR Apache-2\.0", re.I)),
    ("mizan-mit-or-apache",
     re.compile(r"Mizan[^.\n]{0,60}\bMIT OR Apache-2\.0\b", re.I)),
]
STALE_EXEMPT = {
    "tools/audit_claims.py",
    "tools/test_audit_claims.py",
    "tools/publish_corrections.py",
    "tools/test_publish_corrections.py",
}

# Unqualified absolute claims: block in current-facing files unless the
# same line carries its qualifier/negation.
ABSOLUTE_PATTERNS = [
    ("proves-general-intelligence",
     re.compile(r"prov(e|es|en)[^.\n]{0,40}general intelligence", re.I),
     re.compile(r"not|never|no |unproven|does not|cannot|refuted|goal", re.I)),
    ("measures-general-intelligence-unqualified",
     re.compile(r"measures general intelligence", re.I),
     re.compile(r"not|never|goal|whether|earned|unproven|capabilit|would require|no superiority", re.I)),
    ("ready-downloads",
     re.compile(r"(download|ready)[^.\n]{0,40}(binar|archive|package)s?[^.\n]{0,20}"
                r"(available|published|ready)", re.I),
     re.compile(r"not|no |never|until|goal|when", re.I)),
    ("implemented-3d-blender",
     re.compile(r"(3D|Blender|image)[^.\n]{0,40}(implemented|supported|track is|"
                r"measurement track)", re.I),
     re.compile(r"not|future|goal|design|kernel|adapter|unimplemented|no ", re.I)),
    ("validated-thinking-similarity",
     re.compile(r"thinking[- ]similarity[^.\n]{0,40}(validated|proven|measures "
                r"internal)", re.I),
     re.compile(r"not|never|unvalidated|untested|observable", re.I)),
    ("contamination-proof",
     re.compile(r"contamination[- ]proof|first and only|only benchmark", re.I),
     re.compile(r"not|never|no claim|avoid", re.I)),
]


def strip_lean_comments(text: str) -> str:
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1; i += 2
            elif text.startswith("-/", i):
                depth -= 1; i += 2
            else:
                out.append("\n" if text[i] == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i); i = len(text) if j < 0 else j
        else:
            out.append(text[i]); i += 1
    return "".join(out)


def line_count(text: str) -> int:
    if not text:
        return 0
    return text.count("\n") + (0 if text.endswith("\n") else 1)


def compute_facts(contents: dict[str, bytes]) -> dict:
    """Ground truth from the code itself.  Definitions are explicit:
    Rust = crates/**/*.rs, Lean corpus = lean/*.lean, proof cards =
    crates/**/proof/**/*.md (the scopes the docs quote)."""
    texts = {rel: data.decode("utf-8") for rel, data in contents.items()}
    rust = sorted(r for r in texts if r.startswith("crates/") and r.endswith(".rs"))
    lean = sorted(r for r in texts
                  if r.startswith("lean/") and r.endswith(".lean")
                  and "/" not in r[len("lean/"):])
    cards = sorted(r for r in texts
                   if r.startswith("crates/") and "/proof/" in r
                   and r.endswith(".md"))
    crates = sorted({r.split("/")[1] for r in texts
                     if r.startswith("crates/") and len(r.split("/")) > 2})
    theorems = prints = 0
    for rel in lean:
        code = strip_lean_comments(texts[rel])
        theorems += len(re.findall(r"^theorem\b", code, re.M))
        prints += len(re.findall(r"#print axioms", code))
    functions = sum(len(re.findall(r"^\s*(?:pub(?:\([^)]*\))?\s+)?"
                                   r"(?:async\s+)?(?:unsafe\s+)?fn\s+\w+",
                                   texts[r], re.M)) for r in rust)
    inline_tests = sum(texts[r].count("#[test]") for r in rust)
    # Direct external dependencies: dependency entries in crate
    # manifests that are not workspace path dependencies.
    direct_external: dict[str, str] = {}
    for rel in sorted(texts):
        if re.fullmatch(r"crates/[^/]+/Cargo\.toml", rel):
            section = ""
            for line in texts[rel].splitlines():
                head = re.match(r"\[(.+)\]", line.strip())
                if head:
                    section = head.group(1)
                    continue
                if "dependencies" not in section:
                    continue
                entry = re.match(r"([\w-]+)\s*=\s*(.+)", line.strip())
                if (entry and "path" not in entry.group(2)
                        and "workspace" not in entry.group(2)
                        and entry.group(1) not in crates):
                    direct_external[entry.group(1)] = entry.group(2).strip()
    lock_packages = []
    if "Cargo.lock" in texts:
        lock_packages = re.findall(r'^\[\[package\]\]\nname = "([^"]+)"',
                                   texts["Cargo.lock"], re.M)
    licence = texts.get("LICENSE", "")
    return {
        "schema": "mizan-facts/1",
        "definitions": {
            "rust_files": "crates/**/*.rs",
            "lean_files": "lean/*.lean (top level)",
            "proof_cards": "crates/**/proof/**/*.md",
            "theorems": "theorem declarations, comments stripped",
            "functions": "fn declarations in crates/**/*.rs",
            "inline_tests": "#[test] markers in crates/**/*.rs",
        },
        "manifest_files": len(texts),
        "manifest_lines": sum(line_count(t) for t in texts.values()),
        "crates": len(crates),
        "crate_names": crates,
        "rust_files": len(rust),
        "rust_lines": sum(line_count(texts[r]) for r in rust),
        "rust_functions": functions,
        "rust_inline_tests": inline_tests,
        "lean_files": len(lean),
        "lean_lines": sum(texts[r].count("\n") for r in lean),
        "lean_theorems": theorems,
        "lean_print_axioms": prints,
        "proof_cards": len(cards),
        "direct_external_dependencies": direct_external,
        "lockfile_packages": len(lock_packages),
        "lockfile_external_packages": len(lock_packages) - len(crates),
        "licence_apache_2_only": "Apache License" in licence
        and "Version 2.0" in licence,
    }


# Numeric statistic claims checked against computed facts.
# (label, regex with one number group, fact key)
STAT_CLAIMS = [
    ("rust_files", re.compile(r"(\d[\d,]*)\s+Rust files?\b"), "rust_files"),
    ("lean_files", re.compile(r"(\d[\d,]*)\s+Lean files?\b"), "lean_files"),
    ("proof_cards", re.compile(r"(\d[\d,]*)\s+proof cards?\b"), "proof_cards"),
    ("theorems", re.compile(r"(\d[\d,]*)\s+theorems\b"), "lean_theorems"),
    ("crates", re.compile(r"(\d[\d,]*)\s+crates\b"), "crates"),
    ("rust_lines", re.compile(r"(\d[\d,]{4,})\s+(?:Rust\s+)?(?:physical\s+|indexed\s+)?lines\b"),
     None),  # resolved by context below
]


def is_current_facing(rel: str) -> bool:
    return any(p.search(rel) for p in CURRENT_FACING)


def is_historical(rel: str) -> bool:
    return rel in HISTORICAL_FILES or rel.startswith(HISTORICAL_PREFIXES)


def audit(contents: dict[str, bytes]) -> dict:
    facts = compute_facts(contents)
    blocking: list[str] = []
    historical_notes: list[str] = []
    lines_scanned = 0
    by_ext: Counter = Counter()
    by_dir: Counter = Counter()
    for rel in sorted(contents):
        text = contents[rel].decode("utf-8")
        by_ext[Path(rel).suffix or "(none)"] += 1
        by_dir[rel.split("/")[0]] += 1
        lines = text.splitlines()
        lines_scanned += len(lines)
        current = is_current_facing(rel)
        historical = is_historical(rel)
        # Whitespace-normalised stale scan (line wrapping cannot hide).
        if rel not in STALE_EXEMPT:
            flat = " ".join(text.split())
            for name, pattern in STALE_PATTERNS:
                if pattern.search(flat):
                    blocking.append(f"{rel}: stale-claim {name}")
        for number, line in enumerate(lines, 1):
            context = "\n".join(lines[max(0, number - 3):number + 2])
            dated = bool(HISTORICAL_MARKERS.search(
                "\n".join(lines[max(0, number - 13):number + 2])))
            for label, pattern, fact_key in STAT_CLAIMS:
                for match in pattern.finditer(line):
                    claimed = int(match.group(1).replace(",", ""))
                    if label in ("theorems", "lean_files", "rust_files",
                                 "proof_cards", "crates") and not re.search(
                            r"corpus|total|files[,/]|files and|files\b.*\blines\b|"
                            r"theorems,|crates,|cards,|snapshot|tree|workspace",
                            line, re.I) and claimed < 1000:
                        continue
                    if "file pairs" in line or "file\npairs" in context:
                        continue
                    if fact_key is None:
                        if ".lean`" in line or not re.search(r"Rust files|Lean files|corpus|total|"
                                         r"indexed lines|physical lines|"
                                         r"line tree|lines,|lines\)|lines\.",
                                         line, re.I):
                            continue
                        # A bare large line count: accept Rust or Lean
                        # total (or their sum, the indexed-lines claim).
                        accepted = {facts["rust_lines"], facts["lean_lines"],
                                    facts["rust_lines"] + facts["lean_lines"]}
                        if claimed in accepted or claimed < 10_000:
                            continue
                        expected = f"one of {sorted(accepted)}"
                    else:
                        # Per-file theorem counts ("ManualTests.lean (26
                        # theorems)") are not corpus claims.
                        if label == "theorems" and (".lean" in line
                                or claimed < 1000):
                            continue
                        if claimed == facts[fact_key]:
                            continue
                        expected = str(facts[fact_key])
                    note = (f"{rel}:{number}: {label} claims {claimed}, "
                            f"computed {expected}: {line.strip()[:120]}")
                    if historical or dated or not current:
                        historical_notes.append(note)
                    else:
                        blocking.append(note)
            if current and not dated:
                for name, pattern, qualifier in ABSOLUTE_PATTERNS:
                    if pattern.search(line) and not qualifier.search(context):
                        blocking.append(
                            f"{rel}:{number}: absolute-claim {name}: "
                            f"{line.strip()[:120]}")
    if "docs/FACTS.json" in contents:
        try:
            stored = json.loads(contents["docs/FACTS.json"].decode("utf-8"))
        except (ValueError, UnicodeDecodeError):
            blocking.append("docs/FACTS.json is not valid JSON")
            stored = {}
        for key, value in stored.items():
            if key in facts and facts[key] != value:
                blocking.append(
                    f"docs/FACTS.json: {key}={value!r} but computed "
                    f"{facts[key]!r}; regenerate with audit_claims.py "
                    "--write-facts docs/FACTS.json")
    # Dependency/licence ground-truth assertions.
    if set(facts["direct_external_dependencies"]) != {"proptest"}:
        blocking.append(
            "direct external dependencies are "
            f"{sorted(facts['direct_external_dependencies'])}, docs claim "
            "proptest only; update docs or this audit deliberately")
    if not facts["licence_apache_2_only"]:
        blocking.append("LICENSE does not state Apache License Version 2.0")
    return {
        "facts": facts,
        "files_scanned": len(contents),
        "lines_scanned": lines_scanned,
        "by_extension": dict(sorted(by_ext.items())),
        "by_top_directory": dict(sorted(by_dir.items())),
        "blocking": blocking,
        "historical_notes": historical_notes,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", default=str(Path(__file__).resolve().parent.parent))
    parser.add_argument("--write-facts", metavar="PATH",
                        help="write computed facts JSON (single source of truth)")
    parser.add_argument("--json", action="store_true", help="machine-readable report")
    args = parser.parse_args()
    source = Path(args.source).resolve()
    contents = read_manifest(source, manifest_paths(source))
    report = audit(contents)
    if args.write_facts:
        target = source / args.write_facts
        target.parent.mkdir(parents=True, exist_ok=True)
        stable = {k: v for k, v in report["facts"].items()
                  if not k.startswith("manifest_")}
        target.write_text(json.dumps(stable, indent=1) + "\n",
                          encoding="utf-8")
        print(f"facts written: {args.write_facts}")
    if args.json:
        print(json.dumps(report, indent=1))
    else:
        facts = report["facts"]
        print(f"audit: {report['files_scanned']} files, "
              f"{report['lines_scanned']} lines scanned line by line")
        print(f"facts: {facts['crates']} crates, {facts['rust_files']} Rust "
              f"files/{facts['rust_lines']} lines/{facts['rust_functions']} "
              f"functions/{facts['rust_inline_tests']} inline tests; "
              f"{facts['lean_files']} Lean files/{facts['lean_lines']} lines/"
              f"{facts['lean_theorems']} theorems/"
              f"{facts['lean_print_axioms']} print-axioms; "
              f"{facts['proof_cards']} proof cards; direct external "
              f"{sorted(facts['direct_external_dependencies'])}; lockfile "
              f"{facts['lockfile_packages']} packages "
              f"({facts['lockfile_external_packages']} external)")
        print(f"historical/dated statistic notes (reported, not blocked): "
              f"{len(report['historical_notes'])}")
        for note in report["historical_notes"][:40]:
            print(f"  historical: {note}")
        if report["blocking"]:
            print(f"BLOCKING contradictions: {len(report['blocking'])}")
            for hit in report["blocking"]:
                print(f"  BLOCK: {hit}")
            return 2
        print("blocking contradictions: 0")
    return 2 if report["blocking"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
