#!/usr/bin/env python3
"""Evaluate generalized Code Atlas on Gemini-suggested Rust+Lean repos.

Inert read-only evaluation: this script reads text with os.walk/tomllib
and the atlas graph builder.  It never builds, imports, or executes
external code (no cargo, no rust-analyzer, no lake, no build scripts,
no git commands inside the external trees), so external semantic
edges are the labelled approximate resolver, not SCIP.  google/anneal
is assessed from GitHub API tree metadata only in this round: its
checkout was not completed (execution-risk stop on the downloaded
content), so no atlas accuracy number is claimed for it.

Ground truth here is independent re-derivation: file discovery by
walk, Cargo internal dependencies by a separate TOML parse, and
gap-signal context classification by path.  Discovery P/R therefore
proves scope handling, not semantic accuracy.
"""
import json, os, re, sys, time, tomllib, urllib.request
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "rust" / "tools"))
import code_atlas as atlas

EXCLUDE = {".git", "target", ".lake", "node_modules"}
# Metadata observed from the GitHub API on 2026-12-20 (see README).
PROJECTS = {
    "rust-lean": {
        "repo": "Verified-zkEVM/rust-lean",
        "commit": "49a83d2a231c24f8a26a694ca2badaa36fb3914d",
        "api_license_spdx": None, "stars": 17, "forks": 5,
        "impact": "hax-merkle/rust/merkle_root_rs/src/lib.rs"},
    "sp1-lean": {
        "repo": "succinctlabs/sp1-lean",
        "commit": "512e944ab2a680593125265694dcbd9b058b4dcb",
        "api_license_spdx": "Apache-2.0", "stars": 30, "forks": 2,
        "impact": "SP1Clean/Extracted/AddChip.lean"},
    "dalek": {
        "repo": "Beneficial-AI-Foundation/curve25519-dalek-lean-verify",
        "commit": "52cad87d054943c96c984d99d9ea9e5d043b0d65",
        "api_license_spdx": "Apache-2.0", "stars": 14, "forks": 18,
        "impact": "curve25519-dalek/src/backend/serial/u64/field.rs"},
    "cedar": {
        "repo": "hardenedlinux/cedar-poo-spec",
        "commit": "cd832a51b669b5faa744f8683ea429136ff72b7b",
        "api_license_spdx": "Apache-2.0", "stars": 2, "forks": 2,
        "impact": "rust/core/src/lib.rs"},
}
ANNEAL = {"repo": "google/anneal",
          "commit": "694bbfacf0d2e21181de4801a125525951070bff",
          "api_license_spdx": "Apache-2.0", "stars": 4771, "forks": 159}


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
        table = ((data.get("workspace") or {}).get("dependencies") or {})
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
            "fp_examples": sorted(map(list, got - truth))[:8],
            "fn_examples": sorted(map(list, truth - got))[:8]}


def context_bucket(path):
    low = path.lower()
    for key, needles in (
            ("test", ("test", "tests/", "testing")),
            ("example", ("example", "examples/", "tutorial",
                         "exercise")),
            ("snapshot_xfail", ("snapshot", "xfail", "legacy")),
            ("generated_extracted", ("generated", "extracted",
                                     "extraction", "funs.lean",
                                     "types.lean")),
            ("bench", ("bench", "benchmark")),
            ("doc_site", ("docs/", "doc/", "site/"))):
        if any(n in low for n in needles):
            return key
    return "other"


def classify_hits(examples, total_count):
    """Path-context buckets over the atlas examples (capped at 25).

    Only the examples are classified; when count > len(examples) the
    bucket counts are a sample, labelled as such by the caller.
    """
    return dict(sorted(Counter(
        context_bucket(e["path"]) for e in examples).items()))


def anneal_tree():
    """GitHub API recursive tree metadata only (filenames, no content)."""
    url = ("https://api.github.com/repos/google/anneal/git/trees/"
           + ANNEAL["commit"] + "?recursive=1")
    req = urllib.request.Request(
        url, headers={"User-Agent": "mizan-atlas-audit"})
    try:
        data = json.load(urllib.request.urlopen(req, timeout=60))
    except Exception as exc:  # network/API failure is reported, not hidden
        return {**ANNEAL, "tree_error": repr(exc)}
    paths = [t["path"] for t in data.get("tree", [])
             if t.get("type") == "blob"]
    ext = Counter(Path(p).suffix for p in paths)
    return {**ANNEAL, "tree_truncated": data.get("truncated"),
            "files": len(paths), "rust_files": ext[".rs"],
            "lean_files": ext[".lean"], "toml_files": ext[".toml"],
            "md_files": ext[".md"],
            "license_files": sorted(
                p for p in paths
                if Path(p).name.lower().startswith("license")),
            "top_dirs": Counter(p.split("/")[0] for p in paths
                                ).most_common(15),
            "atlas_run": "not run: checkout not completed "
                         "(execution-risk stop); metadata only"}


def main(base):
    base = Path(base)
    results = {}
    for name, meta in PROJECTS.items():
        root = base / name
        if not root.exists():
            results[name] = {**meta, "missing": True}
            continue
        cfg_path = HERE / "configs" / f"{name}.toml"
        t0 = time.time()
        data = atlas.build(root, config=str(cfg_path))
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
        raw_sorry = 0
        for rel in truth_lean:
            raw_sorry += len(re.findall(
                r"\b(sorry|admit)\b",
                (root / rel).read_text(errors="replace")))
        dev = data["deviation"]
        stem = [(nodes[e["src"]]["path"], nodes[e["dst"]]["path"])
                for e in data["edges"] if e["type"] == "stem_proof_link"]
        lean_imports = [(nodes[e["src"]]["path"], nodes[e["dst"]]["path"])
                        for e in data["edges"]
                        if e["type"] == "lean_import"]
        impact = {}
        for depth in (1, 2):
            rows = atlas.impact(data, meta["impact"], depth=depth)
            impact[f"depth{depth}"] = {
                "query": meta["impact"], "nodes": len(rows),
                "files": sorted({r["path"] for r in rows
                                  if r["kind"] == "file"})[:30],
                "file_count": len({r["path"] for r in rows
                                    if r["kind"] == "file"})}
        gap = {}
        for key, val in dev["gap_signals"].items():
            gap[key] = {"count": val["count"], "files": val["files"],
                        "example_buckets": classify_hits(
                            val["examples"], val["count"]),
                        "examples_classified": len(val["examples"]),
                        "examples": val["examples"][:10]}
        results[name] = {
            **meta, "build_seconds": build_s, "stats": data["stats"],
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
            "gap_signals": gap,
            "raw_sorry_word_upper_bound": raw_sorry,
            "stem_links": len(stem), "stem_link_examples": stem[:15],
            "lean_import_edges": len(lean_imports),
            "lean_import_examples": lean_imports[:10],
            "compression_top50_window_lines": sum(
                c.get("window_saved_lines", c.get("saved_lines", 0))
                for c in data["compression_candidates"][:50]),
            "impact": impact,
        }
        print(name, "build", build_s, "s rs", len(got_rs),
              "lean", len(got_lean), "deps P/R",
              results[name]["cargo_internal_deps"]["precision"],
              results[name]["cargo_internal_deps"]["recall"],
              "sorry", gap["lean_sorry_admit"]["count"], "/", raw_sorry,
              "axiom", gap["lean_axiom_decl"]["count"],
              "unsafe", gap["rust_unsafe"]["count"],
              "stem", len(stem), "lean_imports", len(lean_imports),
              "unlinked_lean", results[name]["lean_without_proof_link"])
    results["anneal"] = anneal_tree()
    print("anneal", results["anneal"].get("files"), "files rs",
          results["anneal"].get("rust_files"), "lean",
          results["anneal"].get("lean_files"),
          results["anneal"].get("tree_error", ""))
    out = HERE / "results.json"
    out.write_text(json.dumps(results, indent=1, ensure_ascii=False))
    print("wrote", out)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1
         else str(Path.home() / "workspace/.atlas-gemini-scratch"))
