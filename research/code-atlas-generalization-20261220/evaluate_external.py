#!/usr/bin/env python3
"""Evaluate generalized Code Atlas on external Rust+Lean projects.

Text-only: this script reads files with os.walk/tomllib and the atlas
graph builder.  It never builds, imports, or executes external code
(no cargo, no rust-analyzer, no build scripts), so semantic edges on
external projects are the labelled approximate resolver, not SCIP.
Ground truth here is independent re-derivation: file discovery by
walk, Cargo internal dependencies by a separate TOML parse, and
gap-signal counts by a separate regex scan.
"""
import json, os, re, sys, time, tomllib
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]
                       / "rust" / "tools"))
import code_atlas as atlas

EXCLUDE = {".git", "target", ".lake", "node_modules"}
PROJECTS = {
    "aeneas": {"repo": "AeneasVerif/aeneas", "license": "Apache-2.0",
               "impact": "tests/src/vec.rs"},
    "hax": {"repo": "cryspen/hax", "license": "Apache-2.0",
            "impact": "hax-types/src/lib.rs"},
    "libcrux": {"repo": "cryspen/libcrux",
                "license": "Apache-2.0 OR MIT", "impact": "traits/src/kem.rs"},
}
CONFIG = {"crate_order": [], "require_proof_cards": False,
          "proof_links": "both", "proof_card_segment": "stem"}


def walk_files(root, suffix):
    out = []
    for dp, dn, fn in os.walk(root):
        dn[:] = [d for d in dn if d not in EXCLUDE]
        for f in fn:
            if f.endswith(suffix):
                out.append(os.path.relpath(os.path.join(dp, f), root))
    return sorted(out)


def truth_cargo_deps(root):
    """Independent internal-dependency derivation from manifests."""
    manifests = walk_files(root, "Cargo.toml")
    pkg_by_dir = {}
    for rel in manifests:
        try:
            data = tomllib.loads((root / rel).read_text(errors="replace"))
        except Exception:
            continue
        name = (data.get("package") or {}).get("name")
        if name:
            pkg_by_dir[str(Path(rel).parent)] = name
    workspace = {}
    for rel in manifests:
        try:
            data = tomllib.loads((root / rel).read_text(errors="replace"))
        except Exception:
            continue
        table = ((data.get("workspace") or {}).get("dependencies")
                 or {})
        for label, spec in table.items():
            if isinstance(spec, dict) and "path" in spec:
                target = os.path.normpath(os.path.join(
                    str(Path(rel).parent), spec["path"]))
                workspace[label] = pkg_by_dir.get(
                    target, spec.get("package") or label)
    deps = set()
    kinds = {"dependencies": "normal", "dev-dependencies": "dev",
             "build-dependencies": "build"}
    for rel in manifests:
        try:
            data = tomllib.loads((root / rel).read_text(errors="replace"))
        except Exception:
            continue
        src = pkg_by_dir.get(str(Path(rel).parent))
        if not src:
            continue
        tables = [(data.get(k), v) for k, v in kinds.items()]
        for target in (data.get("target") or {}).values():
            if isinstance(target, dict):
                tables += [(target.get(k), "target:" + v)
                           for k, v in kinds.items()]
        for table, kind in tables:
            if not isinstance(table, dict):
                continue
            for label, spec in table.items():
                if not isinstance(spec, dict):
                    continue
                if "path" in spec:
                    dst_dir = os.path.normpath(os.path.join(
                        str(Path(rel).parent), spec["path"]))
                    dst = pkg_by_dir.get(
                        dst_dir, spec.get("package") or label)
                    deps.add((src, dst, kind))
                elif spec.get("workspace") is True and label in workspace:
                    deps.add((src, workspace[label], kind))
    dup_names = [n for n, c in Counter(pkg_by_dir.values()).items()
                 if c > 1]
    return deps, dup_names, len(manifests)


def pr(truth, got):
    tp = len(truth & got)
    return {"truth": len(truth), "got": len(got), "tp": tp,
            "fp": len(got - truth), "fn": len(truth - got),
            "precision": round(tp / len(got), 4) if got else None,
            "recall": round(tp / len(truth), 4) if truth else None,
            "fp_examples": sorted(map(list, got - truth))[:5],
            "fn_examples": sorted(map(list, truth - got))[:5]}


def main(base="/tmp/atlas-ext"):
    results = {}
    for name, meta in PROJECTS.items():
        root = Path(base) / name
        if not root.exists():
            results[name] = {"missing": True}
            continue
        cfg = dict(CONFIG, name=name)
        t0 = time.time()
        data = atlas.build(root, config=cfg)
        build_s = round(time.time() - t0, 2)
        nodes = {n["id"]: n for n in data["nodes"]}
        truth_rs = set(walk_files(root, ".rs"))
        truth_lean = set(walk_files(root, ".lean"))
        got_rs = {n["path"] for n in data["nodes"]
                  if n["kind"] == "file" and n["lang"] == "rust"}
        got_lean = {n["path"] for n in data["nodes"]
                    if n["kind"] == "file" and n["lang"] == "lean"}
        truth_deps, dup_names, n_manifests = truth_cargo_deps(root)
        got_deps = {(nodes[e["src"]]["name"], nodes[e["dst"]]["name"],
                     e.get("dep_kind"))
                    for e in data["edges"]
                    if e["type"] == "cargo_dependency"}
        # Independent sorry/admit word scan (no comment stripping):
        # an upper bound the atlas signal must not exceed.
        raw_sorry = 0
        for rel in truth_lean:
            raw_sorry += len(re.findall(
                r"\b(sorry|admit)\b",
                (root / rel).read_text(errors="replace")))
        dev = data["deviation"]
        stem = [(nodes[e["src"]]["path"], nodes[e["dst"]]["path"])
                for e in data["edges"] if e["type"] == "stem_proof_link"]
        impact_rows = atlas.impact(data, meta["impact"], depth=1)
        results[name] = {
            **meta, "build_seconds": build_s,
            "stats": data["stats"],
            "discovery_rust": pr(truth_rs, got_rs),
            "discovery_lean": pr(truth_lean, got_lean),
            "cargo_manifests": n_manifests,
            "duplicate_package_names": dup_names,
            "cargo_internal_deps": pr(truth_deps, got_deps),
            "deviation_count": dev["deviation_count"],
            "crate_cycles": dev["crate_dependency_cycles"],
            "rust_without_proof_card":
                len(dev["rust_files_without_proof_card"]),
            "lean_without_proof_link":
                len(dev["lean_files_without_proof_link"]),
            "gap_signals": {k: {"count": v["count"],
                                "files": v["files"],
                                "examples": v["examples"][:5]}
                            for k, v in dev["gap_signals"].items()},
            "raw_sorry_word_upper_bound": raw_sorry,
            "stem_links": len(stem),
            "stem_link_examples": stem[:10],
            "impact_depth1": {
                "query": meta["impact"],
                "nodes": len(impact_rows),
                "files": sorted({r["path"] for r in impact_rows
                                  if r["kind"] == "file"})[:20]},
        }
        print(name, "build", build_s, "s rs", len(got_rs),
              "lean", len(got_lean), "deps P/R",
              results[name]["cargo_internal_deps"]["precision"],
              results[name]["cargo_internal_deps"]["recall"],
              "sorry", dev["gap_signals"]["lean_sorry_admit"]["count"],
              "/", raw_sorry, "stem", len(stem))
    out = Path(__file__).with_name("results.json")
    out.write_text(json.dumps(results, indent=1, ensure_ascii=False))
    print("wrote", out)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "/tmp/atlas-ext")
