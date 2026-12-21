#!/usr/bin/env python3
"""Local precondition audit for the 9 untested K clauses (2026-12-21).

PRESPECIFICATION (written before this script was run; the aggregate
matrix statement that no clause is cleanly locally testable was already
known, so this is a prespecified operationalisation, not blind
preregistration).

Clause thresholds, copied from
``research/k1-k7-status-matrix-20261220.md`` (which consolidates
``research/syndrome-witness-prior-art-20261219.md`` section 6):

- K1b: kill if syndrome decode does not beat the violated-constraint
  list on cause-label accuracy / next-task prediction by >=5 pp /
  AUC +0.03.
- K2b: kill if model accuracy check-only is within 5 pp of
  full-prompt accuracy.
- K2c: kill if removing intended rules drops model accuracy <5 pp.
- K3a: kill the difficulty claim if accuracy is flat or improves
  with larger r after holding size/chain/coupling/prompt length
  constant.
- K3b: kill if correlation of d with difficulty is weaker than
  chain length/coupling.
- K5b: kill if models' underdetermination recognition does not beat
  the forced-guess 1/q baseline interpretation.
- K5c: kill if the false-impossibility rate on unpunctured controls
  is comparable to "correct" ambiguity claims.
- K6a: kill/downgrade if the confirmation replication rate is near
  chance, or the confirmation effect is <50% of discovery with a CI
  including 0.
- K7b: similarity (syndrome vs exact e vs semantic labels) must
  predict held-out behaviour (same model on fresh families,
  model-identity classification, correlated failure on external
  tasks).

Operationalisation of "locally adjudicable" for this audit: a clause
may change verdict from saved data alone ONLY if the saved rows
already realise the frozen design in
``research/k-remaining-model-protocols-20261220.md`` section 11
(K1b cap 1400 with 400 eligible wrong replies; K2b/K2c 200 tasks x
3 arms x 2 models; K3a 4 r levels x 60 x 2; K3b 16 cells x 25 x 2;
K5b/K5c 120 x 2 arms x 2 models; K6a discovery 200x2 + confirmation
300x2; K7b 240 x 4 models), including the required arms, models and
held-out split. Anything less leaves the verdict UNTESTED; code/doc
greps in this script are precondition and overclaim checks only and
can never by themselves kill or save a clause. A killed claim stays
killed regardless of this audit.

The script only reads files and prints JSON to stdout.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

ARM_PATTERNS = {
    "check_only": r"check[s]?[-_ ]only",
    "rules_only": r"rules[-_ ]only",
    "no_rules": r"no[-_ ]rules|without[-_ ]rules|rules[-_ ]removed",
    "underdetermined": r"underdetermined",
    "punctured": r"punctured|puncture",
    "confirmation_arm": r"confirmation[-_ ](arm|seed|task|run)",
    "discovery_arm": r"discovery[-_ ](arm|seed|task|run)",
}

DOC_FILES = ["README.md", "ARCHITECTURE.md", "CHANGELOG.md", "ROADMAP.md"]

# Phrases that would be overclaims if stated without a negation or an
# untested/killed qualifier on the same line.
OVERCLAIM_PATTERNS = {
    "locked_confirmation_proves": r"locked confirmation proves",
    "distance_equals_difficulty": r"distance\s*=\s*difficulty|distance-equals-difficulty",
    "similarity_validated": r"similarity (is|was) validated|validated similarity",
    "ambiguity_probe_measures": r"ambiguity probe measures|probe measures ambiguity",
    "syndrome_diagnoses": r"syndrome (decode )?(diagnoses|identifies the cause)",
}
QUALIFIER = re.compile(r"\b(no|not|never|untested|killed|demoted|unvalidated)\b", re.I)


def load_jsonl(path: Path) -> list[dict]:
    rows: list[dict] = []
    if not path.exists():
        return rows
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict):
            rows.append(value)
    return rows


def count_arm_labels(run_dirs: list[Path]) -> dict:
    """Count saved rows/files mentioning each ablation/arm label."""
    result = {}
    files = sorted({p for d in run_dirs if d.exists() for p in d.glob("*.jsonl")})
    texts = {}
    for path in files:
        texts[path] = path.read_text(encoding="utf-8", errors="replace")
    for name, pattern in ARM_PATTERNS.items():
        regex = re.compile(pattern, re.I)
        hit_files = 0
        hit_lines = 0
        for text in texts.values():
            lines = [ln for ln in text.splitlines() if regex.search(ln)]
            if lines:
                hit_files += 1
                hit_lines += len(lines)
        result[name] = {"files": hit_files, "rows": hit_lines}
    result["_jsonl_files_scanned"] = len(files)
    return result


def valid_scored_ids(rows: list[dict]) -> set[str]:
    """Ids with a verdict, a non-empty reply/answer, and no error."""
    ids = set()
    for row in rows:
        if "verdict" not in row or row.get("error"):
            continue
        reply = row.get("reply_verbatim", row.get("answer", ""))
        if reply is None or str(reply).strip() == "":
            continue
        if "id" in row:
            ids.add(str(row["id"]))
    return ids


def overlap_report(run_dir: Path, names: dict[str, str]) -> dict:
    per_model = {}
    for label, filename in names.items():
        per_model[label] = valid_scored_ids(load_jsonl(run_dir / filename))
    sets = list(per_model.values())
    common = set.intersection(*sets) if sets else set()
    return {
        "valid_scored_per_model": {k: len(v) for k, v in sorted(per_model.items())},
        "common_valid_scored_ids": len(common),
    }


def struct_fields(source: str, struct_name: str) -> list[str]:
    """Field declaration lines of a simple Rust struct (best effort)."""
    match = re.search(
        rf"pub struct {re.escape(struct_name)} \{{(.*?)\n\}}", source, re.S
    )
    if not match:
        return []
    fields = []
    for line in match.group(1).splitlines():
        line = line.strip()
        if re.match(r"(pub\s+)?[a-z_]+\s*:", line):
            fields.append(line)
    return fields


def code_audit(rust_root: Path) -> dict:
    crates = rust_root / "crates"
    rs_files = sorted(crates.rglob("*.rs")) if crates.exists() else []
    syndrome_files = [
        str(p.relative_to(rust_root))
        for p in rs_files
        if "syndrome" in p.read_text(encoding="utf-8", errors="replace").lower()
    ]
    witness_path = crates / "engine-complexity" / "src" / "syndrome_witness.rs"
    witness = (
        witness_path.read_text(encoding="utf-8", errors="replace")
        if witness_path.exists()
        else ""
    )
    pcas_refs = []
    for path in rs_files:
        if path.name == "pcas_lc.rs":
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        hits = len(re.findall(r"lock_hypothesis|confirm_bound|LockedHypothesis", text))
        if hits:
            pcas_refs.append({"file": str(path.relative_to(rust_root)), "hits": hits})
    underdetermined_hits = sum(
        len(re.findall(r"underdetermined", p.read_text(encoding="utf-8", errors="replace"), re.I))
        for p in rs_files
    )
    return {
        "rust_files_scanned": len(rs_files),
        "files_mentioning_syndrome": syndrome_files,
        "puzzle_fields": struct_fields(witness, "Puzzle"),
        "presented_puzzle_fields": struct_fields(witness, "PresentedPuzzle"),
        "puzzle_serialize_derive": bool(
            re.search(r"#\[derive\([^\]]*Serialize[^\]]*\)\]\s*\npub struct Puzzle", witness)
        ),
        "puncture_pub_fn": bool(re.search(r"pub fn puncture", witness)),
        "underdetermined_hits_in_crates": underdetermined_hits,
        "pcas_lc_refs_outside_module": pcas_refs,
    }


def doc_audit(rust_root: Path) -> dict:
    overclaims = {}
    untested_lines = 0
    for name in DOC_FILES:
        path = rust_root / name
        if not path.exists():
            continue
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
        for i, line in enumerate(lines):
            if "untested" in line.lower():
                untested_lines += 1
            # Qualifier window: wrapped doc lines put "no"/"not" on the
            # neighbouring line, so judge the 3-line window, not one line.
            window = " ".join(lines[max(0, i - 1):i + 2])
            for label, pattern in OVERCLAIM_PATTERNS.items():
                if re.search(pattern, line, re.I) and not QUALIFIER.search(window):
                    overclaims.setdefault(label, []).append(f"{name}: {line.strip()}")
    return {
        "doc_files": DOC_FILES,
        "lines_mentioning_untested": untested_lines,
        "unqualified_overclaim_lines": overclaims,
    }


def task_field_audit(run_dirs: list[Path]) -> dict:
    """Keys present in saved task/battery JSON files (K3 precondition)."""
    wanted = {"r", "d", "redundancy", "minimum_distance", "min_distance",
              "chain_length", "coupling", "distance"}
    found: Counter = Counter()
    files = sorted({p for d in run_dirs if d.exists() for p in d.glob("*.json")})
    for path in files:
        try:
            data = json.loads(path.read_text(encoding="utf-8", errors="replace"))
        except (json.JSONDecodeError, OSError):
            continue
        stack = [data]
        keys = set()
        while stack:
            item = stack.pop()
            if isinstance(item, dict):
                keys.update(str(k) for k in item)
                stack.extend(item.values())
            elif isinstance(item, list):
                stack.extend(item)
        for key in wanted & keys:
            found[key] += 1
    task_like = [p for p in files
                  if "task" in p.name or "battery" in p.name or "prompts" in p.name]
    return {"task_json_files_scanned": len(files),
            "task_like_files": len(task_like),
            "files_with_key": dict(sorted(found.items()))}


def sol_inventory(run_dir: Path) -> dict:
    rows = load_jsonl(run_dir / "sol-all-branches-20261220.jsonl")
    scored = [r for r in rows if r.get("verdict") is not None]
    verdicts = Counter(str(r["verdict"]) for r in scored)
    relational = [r for r in scored if r.get("branch") == "relational-rules"]
    relational_verdicts = Counter(str(r["verdict"]) for r in relational)
    return {
        "rows_total": len(rows),
        "rows_scored": len(scored),
        "verdicts": dict(sorted(verdicts.items())),
        "relational_scored": len(relational),
        "relational_verdicts": dict(sorted(relational_verdicts.items())),
        "branches": dict(sorted(Counter(str(r.get("branch")) for r in scored).items())),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust-root", default=str(Path(__file__).resolve().parent.parent))
    parser.add_argument("--parent-runs", default=None,
                        help="optional runs/ dir beside the rust tree")
    args = parser.parse_args(argv)
    rust_root = Path(args.rust_root)
    run_dirs = [rust_root / "runs"]
    if args.parent_runs:
        run_dirs.append(Path(args.parent_runs))
    report = {
        "code": code_audit(rust_root),
        "docs": doc_audit(rust_root),
        "arm_labels_in_saved_rows": count_arm_labels(run_dirs),
        "task_fields": task_field_audit(run_dirs),
        "sol_all_branches": sol_inventory(rust_root / "runs"),
        "final_rust_overlap": overlap_report(rust_root / "runs", {
            "sol": "final-rust-sol-20261218.jsonl",
            "deepseek": "final-rust-deepseek1214-20261218.jsonl",
            "astra": "final-rust-astra-20261218.jsonl",
            "gemini": "gemini-spatial-20261218.jsonl",
        }),
        "noise_ladder_overlap": overlap_report(rust_root / "runs", {
            "sol": "noise-ladder-sol-20261218.jsonl",
            "deepseek": "noise-ladder-deepseek1214-20261218.jsonl",
            "muse_in_agent": "noise-ladder-muse-20261218.jsonl",
        }),
    }
    print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
