#!/usr/bin/env python3
"""Mizan Code Atlas: a multidimensional relation map of this codebase.

Why this ships with the project: the engine is large (90 Rust files,
~123k lines; 67 Lean files, ~64k lines) and hard to hold in one head,
human or model. The atlas applies the same generalized pattern
machinery as the measurement engine to the code itself:

  * nodes        = degrees of freedom (files, items, symbols, cards)
  * edges        = typed relations, one relation *dimension* per kind
  * deviation    = distance from a declared architecture/spec
  * attack       = targeted impact / mutation probes (what breaks if
                   this changes?)
  * compression  = duplicate candidates that may only be accepted
                   through the test + proof gate, never by deletion

Relation dimensions (kept separate in the data; never merged silently):

  D1 structure    containment: crate -> file -> item
  D2 declared     Cargo path dependencies and `use` statement text
  D3 semantic     definition / reference / import occurrences.
                  Compiler-accurate when a rust-analyzer SCIP index
                  is supplied (`--run-scip` or `--scip PATH`);
                  otherwise name-based and labelled approximate.
  D4 proof        proof-card -> Rust segment, proof-card -> Lean file
                  only for explicit canonical declarations, never for
                  a filename merely mentioned in prose
  D5 duplication  repeated normalized line sequences (compression
                  candidates; a signal, never a deletion proof)
  D6 impact       derived reverse reachability (change propagation)

2D / 3D pictures are *projections* of these dimensions plus node
features (size, layer, degree, risk proxy). A projection provably
loses information (see tools/code-atlas/CodeAtlasProofs.lean), so the
JSON graph and the queries are the source of truth, not the picture.
"Beyond 3D" here means more typed relation layers in the data model
(a multilayer graph), not physical extra dimensions.

Precision is explicit on every edge: "compiler" (SCIP), "exact"
(containment / declared manifest / card path), "declared-text"
(`use` text, resolution not checked), or "approximate" (name match).
Approximate edges are never silently upgraded.

Stdlib only. Generated outputs go to tools/code-atlas/out/ (ignored
by git); small committed views live in docs/code-atlas/.

Generalized use on any Rust + Lean 4 project: drop a simple
`code-atlas.toml` at the project root (or pass `--config`):

    name = "my-project"
    rust = ["crates/**/*.rs"]          # default ["**/*.rs"]
    lean = ["lean/**/*.lean"]          # default ["**/*.lean"]
    proof_cards = ["crates/**/proof/**/*.md"]
    exclude = ["target/**", ".lake/**"]
    crate_order = ["core", "api"]      # declared layering; [] = none
    require_proof_cards = true         # default: only if cards exist
    proof_links = "both"               # cards | stem | both
    proof_card_segment = "path"        # path | stem
    proof_link_pairs = ["src/lib.rs -> lean/Lib.lean"]  # extraction
    extraction_links = "infer"  # infer | off (strong evidence only)
    audit_baseline = "atlas-baseline.json"  # optional hash baseline
    suggestions = true          # separate unproven-suggestion section
    fuzz_plan = true            # guarded fuzz/property target plan

With no config, discovery is layout-agnostic (**/*.rs, **/*.lean,
**/proof/**/*.md, excluding .git/target/.lake/node_modules) and no
layering or proof-card requirement is invented: undeclared specs are
reported as coverage gaps, never as deviations.  Stem proof links
(Rust `vec-methods.rs` <-> Lean `VecMethods.lean`) are labelled
approximate name-convention edges, never exact proof links.
"""

import argparse
import fnmatch
import hashlib
import json
import math
import re
import shutil
import subprocess
import sys
import time
import tomllib
from collections import Counter, defaultdict, deque
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT_DEFAULT = Path(__file__).resolve().parent / "code-atlas" / "out"
# Bump whenever graph semantics change. The cache fingerprint also
# hashes this file, so an algorithm edit cannot reuse a stale graph.
ATLAS_SCHEMA_VERSION = 6

# Declared crate layering: a crate may depend only on crates listed
# before it. Deviation = a declared dependency that violates this.
CRATE_ORDER = [
    "engine-core", "engine-rules", "engine-verify", "engine-uniqueness",
    "engine-text", "engine-generation", "engine-audit",
    "engine-complexity", "engine-extensions", "engine-cli",
]

DEFAULT_CONFIG = {
    "name": "",
    "rust": ["**/*.rs"],
    "lean": ["**/*.lean"],
    "proof_cards": ["**/proof/**/*.md"],
    "exclude": ["target/**", ".git/**", ".lake/**",
                "node_modules/**", "**/target/**", "**/.lake/**"],
    # Declared layering defaults to this project's order; it only
    # fires for crates actually named there.  A config may replace
    # it (including [] to declare no layering).
    "crate_order": list(CRATE_ORDER),
    # None = require cards only when the project has cards at all.
    "require_proof_cards": None,
    "proof_links": "both",
    "proof_card_segment": "path",
    # Explicit extraction pairs "rust/path.rs -> lean/Path.lean".
    # Extraction projects (Hax/Aeneas/SP1-style) relate Rust and Lean
    # by generation, not by name: measured stem links were 0 on
    # rust-lean/dalek/sp1-lean despite real relationships.  Declared
    # pairs are the accuracy-first fix; the atlas does not guess.
    "proof_link_pairs": [],
    # Infer extraction links only from strong, unambiguous evidence:
    # an explicit generated-from Rust path in a Lean header, an
    # extraction config naming both endpoints, or >=3 globally
    # unique item-name matches plus a Hax/Aeneas/Charon fingerprint
    # and a mutual unique best candidate.  Ambiguity emits no edge.
    "extraction_links": "infer",
    # Optional JSON hash baseline for code/proof drift audit.
    "audit_baseline": "",
    # Guarded suggestions are a separate unproven section; they are
    # never edges, deviation, or proof coverage.
    "suggestions": True,
    # Guarded fuzz/property planning only.  Building a plan never
    # executes code; --run-fuzz is the explicit execution opt-in and
    # may run only the allowlisted cargo-test harnesses discovered
    # in the project (see build_fuzz_plan / run_fuzz_plan).
    "fuzz_plan": True,
    # Optional premise registry (sculpting leaf -> theorem/code/test
    # binding, checked by tools/check_premise_registry.py).  Empty =
    # disabled, zero behaviour change.  premise_root is the directory
    # registry paths are relative to (may be ../.. when theorems live
    # in sibling isolated dirs; that fact stays visible, not hidden).
    "premise_registry": "",
    "premise_root": ".",
}
_CONFIG_TYPES = {
    "name": str, "rust": list, "lean": list, "proof_cards": list,
    "exclude": list, "crate_order": list,
    "require_proof_cards": (bool, type(None)),
    "proof_links": str, "proof_card_segment": str,
    "proof_link_pairs": list, "extraction_links": str,
    "audit_baseline": str, "suggestions": bool,
    "fuzz_plan": bool, "premise_registry": str, "premise_root": str,
}


def load_config(root, config=None):
    """Merge defaults + optional code-atlas.toml / dict / path.

    Unknown keys and wrong types fail loudly: a silently ignored
    config key would silently change the measured scope.
    """
    root = Path(root)
    raw = {}
    source = "defaults"
    if isinstance(config, dict):
        raw, source = dict(config), "dict"
    elif config is not None:
        path = Path(config)
        raw = tomllib.loads(path.read_text())
        source = str(path)
    elif (root / "code-atlas.toml").exists():
        path = root / "code-atlas.toml"
        raw = tomllib.loads(path.read_text())
        source = str(path)
    unknown = set(raw) - set(DEFAULT_CONFIG)
    if unknown:
        raise ValueError(
            f"code-atlas config: unknown keys {sorted(unknown)}")
    cfg = {k: (list(v) if isinstance(v, list) else v)
           for k, v in DEFAULT_CONFIG.items()}
    for key, value in raw.items():
        if not isinstance(value, _CONFIG_TYPES[key]):
            raise ValueError(
                f"code-atlas config: {key} has wrong type "
                f"{type(value).__name__}")
        if isinstance(value, list) and not all(
                isinstance(v, str) for v in value):
            raise ValueError(
                f"code-atlas config: {key} must be a list of strings")
        cfg[key] = value
    if cfg["proof_links"] not in ("cards", "stem", "both"):
        raise ValueError("code-atlas config: proof_links must be "
                         "cards|stem|both")
    if cfg["proof_card_segment"] not in ("path", "stem"):
        raise ValueError("code-atlas config: proof_card_segment "
                         "must be path|stem")
    if cfg["extraction_links"] not in ("infer", "off"):
        raise ValueError("code-atlas config: extraction_links must "
                         "be infer|off")
    for pair in cfg["proof_link_pairs"]:
        if pair.count(" -> ") != 1:
            raise ValueError("code-atlas config: proof_link_pairs "
                             "entries must be 'rust.rs -> Lean.lean'")
    cfg["_source"] = source
    return cfg


def _excluded(rel, cfg):
    parts = rel.split("/")
    if any(part in (".git", "target", ".lake", "node_modules")
           for part in parts):
        return True
    return any(fnmatch.fnmatch(rel, pat) for pat in cfg["exclude"])


def _glob_files(root, patterns, cfg):
    """Sorted unique files matching config globs, minus excludes."""
    root = Path(root)
    found = {}
    for pattern in patterns:
        for path in root.glob(pattern):
            if path.is_file():
                rel = str(path.relative_to(root))
                if not _excluded(rel, cfg):
                    found[rel] = path
    return [found[rel] for rel in sorted(found)]


def _manifest_package(manifest_path):
    try:
        data = tomllib.loads(
            Path(manifest_path).read_text(errors="replace"))
    except tomllib.TOMLDecodeError:
        return Path(manifest_path).parent.name
    return ((data.get("package") or {}).get("name")
            or Path(manifest_path).parent.name)


def _manifest_index(root, cfg):
    """dir_rel -> (package_name, manifest_rel) for every Cargo.toml."""
    index = {}
    for manifest in _glob_files(root, ["**/Cargo.toml"], cfg):
        rel = str(manifest.relative_to(root))
        index[str(Path(rel).parent)] = (
            _manifest_package(manifest), rel)
    return index


def _crate_for_rel(rel, manifest_index):
    """Package owning a file: nearest ancestor Cargo.toml, else
    first path component.  Layout-agnostic (crates/, src/, tests/)."""
    parts = rel.split("/")[:-1]
    for i in range(len(parts), -1, -1):
        ancestor = "/".join(parts[:i]) or "."
        if ancestor in manifest_index:
            return manifest_index[ancestor][0]
    return rel.split("/")[0] if "/" in rel else "root"


ITEM = re.compile(
    r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?"
    r"(fn|struct|enum|trait|impl|mod|const|static|type)\s+"
    r"([A-Za-z_][A-Za-z0-9_]*)")
THEOREM = re.compile(
    r"^\s*(theorem|lemma|def|structure|inductive)\s+"
    r"([A-Za-z_][A-Za-z0-9_.']*)")
USE = re.compile(r"^\s*(?:pub(?:\([^)]*\))?\s+)?use\s+([^;]+);")
CALL = re.compile(
    r"(?<![\w.])([A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*)"
    r"\s*(?:::)?\s*\(")
CANONICAL_LEAN_SECTION = re.compile(
    r"^##\s+Canonical Lean file\(s\)\s*$\n(.*?)(?=^##\s+|\Z)",
    re.M | re.S)
MARKDOWN_LEAN_LINK = re.compile(
    r"\[[^\]]*\]\(([^)]*?\.lean)\)")
EXPLICIT_LEAN_DECLARATION = re.compile(
    r"^\s*(?:[-*]\s*)?Lean:\s*`(?:lean/)?([A-Za-z0-9_.-]+\.lean)`\s*$",
    re.M)
TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_]*|\d+|[^\sA-Za-z0-9_]")
CARGO_DEP = re.compile(
    r'^([A-Za-z0-9_-]+)\s*=\s*\{[^}]*path\s*=\s*"\.\./([A-Za-z0-9_-]+)"',
    re.M)
# Workspace-inherited path dependencies: `engine-core = { workspace = true }`
# (the path itself is declared once in the root Cargo.toml).
CARGO_WORKSPACE_DEP = re.compile(
    r"^(engine-[a-z-]+)\s*=\s*\{[^}]*workspace\s*=\s*true", re.M)

DIMENSIONS = {
    "D1_structure": "containment: crate/file/item hierarchy",
    "D2_declared": "declared dependencies: Cargo path deps, use text",
    "D3_semantic": "definition/reference/import occurrences",
    "D4_proof": "explicit proof-card declarations to Rust segments "
                "and canonical Lean files",
    "D5_duplication": "repeated normalized line sequences "
                      "(compression signal)",
    "D6_impact": "derived reverse reachability (change propagation)",
}


@lru_cache(maxsize=None)
def nid(kind, key):
    """Stable numeric identity: kind + 64-bit hash prefix of the key.

    Equal IDs do not prove equal code without injectivity; the ID is
    an address for search/impact, not a certificate.
    """
    return kind + ":" + hashlib.sha256(key.encode()).hexdigest()[:16]


def is_local_symbol(symbol):
    """SCIP local symbols (`local N`) are scoped to one document.

    Their IDs repeat across documents by design; merging them
    globally (the pre-2026-12-20-fix behaviour) fused unrelated
    locals in different files into one node and destroyed impact
    precision (direct precision 0.074 on scoring.rs). Local symbol
    identity is therefore (document, symbol), never symbol alone.
    """
    return symbol.startswith("local ")


def target_root(document_path, indexed_paths):
    """Cargo target root document for a path (lib/bin/example/test).

    SCIP symbol strings do not encode the Cargo target, so the
    same symbol (e.g. `crate/`, `main().`) is defined once per
    target with an identical string. Identity for such
    multi-definition symbols is scoped to the target root.
    """
    parts = document_path.split("/")
    if len(parts) >= 4 and parts[0] == "crates":
        crate_dir = "/".join(parts[:2])
        if parts[2] in ("examples", "tests", "benches"):
            return document_path
        if parts[2] == "src":
            if parts[3] in ("lib.rs", "main.rs") and len(parts) == 4:
                return document_path
            for root_name in ("lib.rs", "main.rs"):
                candidate = f"{crate_dir}/src/{root_name}"
                if candidate in indexed_paths:
                    return candidate
    return document_path


def symbol_node_id(symbol, document_path, multi_def=frozenset(),
                   indexed_paths=frozenset()):
    if is_local_symbol(symbol):
        return nid("symbol", f"{document_path}::{symbol}")
    if symbol in multi_def:
        scope = target_root(document_path, indexed_paths)
        return nid("symbol", f"{scope}::{symbol}")
    return nid("symbol", symbol)


def parse_cargo_dependencies(manifest_text, workspace_deps=None):
    """Declared path/workspace dependencies with their Cargo kind.

    Returns [(dep_name, dep_dir, kind)] where kind is "normal",
    "dev", "build", or "target:<kind>" for target-specific tables.
    The manifest is parsed as TOML, so multiline tables, renamed
    packages (`package = "..."`), and non-`../` paths are read as
    Cargo reads them rather than by substring regex.  Only path and
    workspace-inherited dependencies are returned: those are the
    workspace-internal edges the atlas models.  A dev dependency is
    never silently counted as normal (measured false positive).
    """
    workspace_deps = workspace_deps or {}
    try:
        data = tomllib.loads(manifest_text)
    except tomllib.TOMLDecodeError:
        return []
    deps = []

    def record(table, kind):
        if not isinstance(table, dict):
            return
        for label, spec in table.items():
            if not isinstance(spec, dict):
                continue
            dep = None
            if "path" in spec:
                dep = Path(str(spec["path"])).name
            elif spec.get("workspace") is True:
                dep = workspace_deps.get(label, label)
            if dep:
                deps.append((label, dep, kind))

    record(data.get("dependencies"), "normal")
    record(data.get("dev-dependencies"), "dev")
    record(data.get("build-dependencies"), "build")
    for target in (data.get("target") or {}).values():
        if isinstance(target, dict):
            record(target.get("dependencies"), "target:normal")
            record(target.get("dev-dependencies"), "target:dev")
            record(target.get("build-dependencies"), "target:build")
    return deps


def parse_cargo_dependencies_detailed(manifest_text,
                                      workspace_deps=None,
                                      known_packages=None):
    """Like parse_cargo_dependencies but keeps the written path.

    Returns [{label, dep, path, kind}]; `path` is the manifest's
    path value (or None for workspace-inherited), so callers can
    resolve it relative to the manifest directory in any layout
    instead of assuming `../<crate>`.
    """
    workspace_deps = workspace_deps or {}
    try:
        data = tomllib.loads(manifest_text)
    except tomllib.TOMLDecodeError:
        return []
    deps = []

    def record(table, kind):
        if not isinstance(table, dict):
            return
        for label, spec in table.items():
            if not isinstance(spec, dict):
                continue
            if "path" in spec:
                deps.append({"label": label,
                             "dep": spec.get("package") or label,
                             "path": str(spec["path"]),
                             "kind": kind})
            elif spec.get("workspace") is True:
                # A workspace-inherited dependency is internal only
                # when the workspace table gives it a path, or the
                # label is a known local package.  Otherwise it is
                # an external registry dependency inherited through
                # the workspace (measured FP: precision 0.49 on
                # cryspen/hax when these were counted internal).
                if label in workspace_deps:
                    dep = workspace_deps[label]
                elif known_packages is None or \
                        label in known_packages:
                    dep = label
                else:
                    continue
                deps.append({"label": label, "dep": dep,
                             "path": None, "kind": kind})

    record(data.get("dependencies"), "normal")
    record(data.get("dev-dependencies"), "dev")
    record(data.get("build-dependencies"), "build")
    for target in (data.get("target") or {}).values():
        if isinstance(target, dict):
            record(target.get("dependencies"), "target:normal")
            record(target.get("dev-dependencies"), "target:dev")
            record(target.get("build-dependencies"), "target:build")
    return deps


def _workspace_dependency_map(root, cfg=None):
    """Workspace-inherited dependency label -> package name.

    Reads every Cargo.toml under the root (any layout), resolving
    workspace path dependencies to the target package name.
    """
    root = Path(root)
    cfg = cfg or load_config(root)
    index = _manifest_index(root, cfg)
    out = {}
    for manifest in _glob_files(root, ["**/Cargo.toml"], cfg):
        try:
            data = tomllib.loads(manifest.read_text(errors="replace"))
        except tomllib.TOMLDecodeError:
            continue
        table = ((data.get("workspace", {}) or {})
                 .get("dependencies", {}) or {})
        manifest_dir = manifest.parent
        for label, spec in table.items():
            if isinstance(spec, dict) and "path" in spec:
                target = (manifest_dir / str(spec["path"])).resolve()
                try:
                    target_rel = str(target.relative_to(
                        root.resolve()))
                except ValueError:
                    target_rel = None
                if target_rel in index:
                    out[label] = index[target_rel][0]
                else:
                    out[label] = spec.get("package") or Path(
                        str(spec["path"])).name
    return out


_PROOF_LABEL = re.compile(
    r"^\s*(?:[-*]\s*)?(?:\*\*)?(?:proof|lean|canonical(?:\s+lean)?"
    r"(?:\s+proofs?|\s+files?)?)(?:\*\*)?\s*[:\-]",
    re.IGNORECASE)
_PROOF_NEGATION = re.compile(
    r"\b(not|no|never|contrast|instead|unlike|excluded?)\b",
    re.IGNORECASE)


def parse_proof_links(card_text, lean_names):
    """Intended proof-card -> Lean links vs mere mentions.

    A Lean file is an intended link only when the card declares it:
    listed under a "Canonical Lean file(s)" heading, or named on an
    explicit Proof:/Lean: label line without negation. Any other
    occurrence (contrast, comparison, prose) is a mention, recorded
    separately and never an impact edge. Substring mention matching
    was measured at precision 0.750 on planted cards; declaration
    parsing is the semantic fix. Returns (intended, mentions) as
    sets of Lean file names.
    """
    intended, mentioned = set(), set()
    in_canonical = False
    for line in card_text.splitlines():
        heading = re.match(r"^#{1,6}\s+(.*)", line)
        if heading:
            in_canonical = "canonical" in heading.group(1).lower() \
                and "lean" in heading.group(1).lower()
            continue
        names_here = {name for name in lean_names if name in line}
        mentioned |= names_here
        if not names_here:
            continue
        if _PROOF_NEGATION.search(line):
            continue
        if in_canonical and (
                MARKDOWN_LEAN_LINK.search(line)
                or re.match(r"^\s*[-*]\s+`(?:lean/)?"
                            r"[A-Za-z0-9_.-]+\.lean`", line)):
            # Canonical section prose is still prose; only a link or
            # a listed declaration is a proof link.
            intended |= names_here
        elif _PROOF_LABEL.match(line):
            intended |= names_here
    return intended, mentioned - intended


def _module_parts(rel, crate=""):
    """Best-effort Rust module path in any layout.

    Returns (crate, [module, ...]) where lib.rs/main.rs/mod.rs map
    to their containing module.  The tail after the first `src/`
    segment is the module path (crates/<c>/src/..., <c>/src/...,
    src/... all work); without `src/`, directory components plus
    the file stem are used.  `crate` is the owning package name
    when known.  Approximate resolver only; SCIP does not use it.
    """
    parts = rel.split("/")
    if "src" in parts:
        tail = parts[parts.index("src") + 1:]
        if not crate and parts.index("src") >= 1:
            crate = parts[parts.index("src") - 1]
    else:
        tail = list(parts)
        if not crate:
            crate = parts[0] if len(parts) > 1 else ""
    if tail and tail[-1] in ("lib.rs", "main.rs", "mod.rs"):
        tail = tail[:-1]
    elif tail:
        tail[-1] = tail[-1][:-3]  # strip .rs
    return crate.replace("_", "-"), tail


def _strip_rust_comments_and_strings(text):
    """Blank comments/char/string contents, preserving line breaks.

    Approximate reference scanning must not treat a call written in a
    comment or string as a code reference.  Raw strings and nested
    block comments are handled; lifetimes are left alone.
    """
    out = []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("//", i):
            end = text.find("\n", i)
            end = n if end < 0 else end
            out.append(" " * (end - i))
            i = end
        elif text.startswith("/*", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/*", j):
                    depth += 1
                    j += 2
                elif text.startswith("*/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            out.append("".join("\n" if c == "\n" else " "
                               for c in text[i:j]))
            i = j
        elif text[i] == '"' or (
                text[i] == "r" and i + 1 < n
                and (text[i + 1] == '"' or text[i + 1] == "#")):
            # String or raw string: blank through its terminator.
            j = i
            hashes = 0
            if text[j] == "r":
                j += 1
                while j < n and text[j] == "#":
                    hashes += 1
                    j += 1
            if j < n and text[j] == '"':
                j += 1
                if hashes:
                    endmark = '"' + "#" * hashes
                    end = text.find(endmark, j)
                    j = n if end < 0 else end + len(endmark)
                else:
                    while j < n:
                        if text[j] == "\\":
                            j += 2
                        elif text[j] == '"':
                            j += 1
                            break
                        else:
                            j += 1
                out.append("".join("\n" if c == "\n" else " "
                                   for c in text[i:j]))
                i = j
            else:
                out.append(text[i])
                i += 1
        elif text[i] == "'" and i + 2 < n and text[i + 2] == "'":
            out.append("   ")
            i += 3
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _expand_use_tree(tree, prefix=()):
    """Expand a Rust use tree into (path_segments, alias) pairs."""
    tree = tree.strip()
    if tree.endswith(";"):
        tree = tree[:-1].strip()
    if "{" in tree:
        head, rest = tree.split("{", 1)
        head_parts = tuple(p for p in head.strip().strip(":").split("::")
                           if p)
        inner = rest.rsplit("}", 1)[0]
        out = []
        # Split top-level commas only (nested braces stay intact).
        depth, start = 0, 0
        pieces = []
        for idx, char in enumerate(inner):
            if char == "{":
                depth += 1
            elif char == "}":
                depth -= 1
            elif char == "," and depth == 0:
                pieces.append(inner[start:idx])
                start = idx + 1
        pieces.append(inner[start:])
        for piece in pieces:
            if piece.strip():
                out.extend(_expand_use_tree(
                    piece, prefix + head_parts))
        return out
    alias = None
    if " as " in tree:
        tree, alias = [p.strip() for p in tree.split(" as ", 1)]
    parts = tuple(p.strip() for p in tree.split("::") if p.strip())
    if not parts:
        return []
    if parts[-1] == "*":
        return [(prefix + parts, None)]
    return [(prefix + parts, alias or parts[-1])]


def _resolve_item_path(parts, current_crate, current_module,
                       item_index):
    """Resolve path segments to one item id, or None if not unique.

    Precision-first: ambiguity returns None rather than guessing.
    `item_index` maps (crate, module_tuple, name) -> [item ids].
    """
    if not parts:
        return None
    parts = list(parts)
    if parts[0] == "crate":
        crate, module, rest = current_crate, [], parts[1:]
    elif parts[0] == "self":
        crate, module, rest = current_crate, list(current_module), parts[1:]
    elif parts[0] == "super":
        ups = 0
        while ups < len(parts) and parts[ups] == "super":
            ups += 1
        if ups > len(current_module):
            return None
        crate = current_crate
        module = list(current_module[:len(current_module) - ups])
        rest = parts[ups:]
    else:
        crate = parts[0].replace("_", "-")
        module, rest = [], parts[1:]
    if not rest:
        return None
    name = rest[-1]
    module = module + rest[:-1]
    candidates = item_index.get((crate, tuple(module), name), [])
    return candidates[0] if len(candidates) == 1 else None


def _clone_candidates(lines_index, window=5, top=50):
    """Repeated contiguous normalized line sequences.

    A single repeated line (derive attribute, assertion, simp) is a
    weak compression signal; a repeated block is the candidate unit.
    Sequences made only of braces/trivial lines are excluded.  This
    remains a signal: acceptance still requires the test/proof gate.
    """
    trivial = {"}", "{", "};", ")", ");", "]", "],", "else {",
               "#[derive(Debug, Clone)]"}
    by_file = defaultdict(list)
    for entry in lines_index:
        text = re.sub(r"\s+", " ", entry["text"].strip())
        by_file[entry["path"]].append((entry["line"], text))
    groups = defaultdict(list)
    for path, rows in by_file.items():
        meaningful = [(line, text) for line, text in rows
                      if text and not text.startswith("//")]
        for start in range(len(meaningful) - window + 1):
            seq = tuple(text for _line, text
                        in meaningful[start:start + window])
            if sum(text not in trivial and len(text) >= 8
                   for text in seq) < window - 1:
                continue
            groups[seq].append(
                f"{path}:{meaningful[start][0]}")
    candidates = []
    for seq, occurrences in groups.items():
        if len(occurrences) < 2:
            continue
        candidates.append({
            "text": "\n".join(seq),
            "count": len(occurrences),
            "window_lines": window,
            "example": occurrences[0],
            "examples": occurrences[:5],
            "saved_lines": (len(occurrences) - 1) * window,
        })
    candidates.sort(key=lambda c: (-c["saved_lines"], c["example"]))
    return candidates[:top]


# ---------------------------------------------------------------- SCIP
# Minimal protobuf wire reader for the SCIP index format
# (https://github.com/sourcegraph/scip, scip.proto). Only the fields
# the atlas needs are interpreted; unknown fields are skipped.

def _varint(buf, pos):
    result = shift = 0
    while True:
        byte = buf[pos]
        pos += 1
        result |= (byte & 0x7F) << shift
        if not byte & 0x80:
            return result, pos
        shift += 7


def _fields(buf):
    """Yield (field_number, wire_type, value) for one message."""
    pos = 0
    while pos < len(buf):
        key, pos = _varint(buf, pos)
        number, wire = key >> 3, key & 7
        if wire == 0:
            value, pos = _varint(buf, pos)
        elif wire == 2:
            length, pos = _varint(buf, pos)
            value = buf[pos:pos + length]
            pos += length
        elif wire == 5:
            value = buf[pos:pos + 4]
            pos += 4
        elif wire == 1:
            value = buf[pos:pos + 8]
            pos += 8
        else:
            raise ValueError(f"unsupported protobuf wire type {wire}")
        yield number, wire, value


def _packed_ints(buf):
    out, pos = [], 0
    while pos < len(buf):
        value, pos = _varint(buf, pos)
        out.append(value)
    return out


# SCIP SymbolRole bits (scip.proto).
ROLE_DEFINITION = 0x1
ROLE_IMPORT = 0x2
ROLE_WRITE = 0x4
ROLE_READ = 0x8
ROLE_TEST = 0x20


def parse_scip(data):
    """Parse a SCIP index into documents with occurrences/symbols.

    Returns list of dicts: path, occurrences [(range, symbol, roles)],
    symbols {symbol: {display_name, kind, enclosing, relationships}}.
    """
    documents = []
    for number, _wire, value in _fields(data):
        if number != 2:  # Index.documents
            continue
        doc = {"path": "", "occurrences": [], "symbols": {}}
        for fnum, _w, fval in _fields(value):
            if fnum == 1:  # Document.relative_path
                doc["path"] = fval.decode("utf-8", "replace")
            elif fnum == 2:  # Document.occurrences
                occ = {"range": [], "symbol": "", "roles": 0}
                for onum, owire, oval in _fields(fval):
                    if onum == 1 and owire == 2:
                        occ["range"] = _packed_ints(oval)
                    elif onum == 2:
                        occ["symbol"] = oval.decode("utf-8", "replace")
                    elif onum == 3:
                        occ["roles"] = oval
                if occ["symbol"]:
                    doc["occurrences"].append(occ)
            elif fnum == 3:  # Document.symbols (SymbolInformation)
                info = {"display_name": "", "kind": 0, "enclosing": "",
                        "relationships": []}
                symbol = ""
                for snum, _sw, sval in _fields(fval):
                    if snum == 1:
                        symbol = sval.decode("utf-8", "replace")
                    elif snum == 4:  # relationships
                        rel = {"symbol": "", "is_reference": False,
                               "is_implementation": False,
                               "is_type_definition": False,
                               "is_definition": False}
                        for rnum, _rw, rval in _fields(sval):
                            if rnum == 1:
                                rel["symbol"] = rval.decode(
                                    "utf-8", "replace")
                            elif rnum == 2:
                                rel["is_reference"] = bool(rval)
                            elif rnum == 3:
                                rel["is_implementation"] = bool(rval)
                            elif rnum == 4:
                                rel["is_type_definition"] = bool(rval)
                            elif rnum == 5:
                                rel["is_definition"] = bool(rval)
                        info["relationships"].append(rel)
                    elif snum == 5:
                        info["kind"] = sval
                    elif snum == 6:
                        info["display_name"] = sval.decode(
                            "utf-8", "replace")
                    elif snum == 8:
                        info["enclosing"] = sval.decode(
                            "utf-8", "replace")
                if symbol:
                    doc["symbols"][symbol] = info
        documents.append(doc)
    return documents


def run_scip(root, out_path):
    """Invoke rust-analyzer to emit a compiler-accurate SCIP index."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run(
        ["rust-analyzer", "scip", str(root), "--output", str(out_path)],
        capture_output=True, text=True)
    if proc.returncode != 0 or not out_path.exists():
        raise RuntimeError(
            "rust-analyzer scip failed "
            f"(exit {proc.returncode}): {proc.stderr[-2000:]}")
    return proc.stderr


# ---------------------------------------------------------------- graph


def premise_stats(root, cfg):
    """Premise-binding counts for Atlas summary, or {} if unconfigured.

    Delegates to check_premise_registry (same directory): binding
    integrity only -- symbols exist, hashes fresh, status earned.
    Never a proof that Rust equals Lean or that a premise is true.
    Unlinked leaves are counted, not hidden; the gate itself is
    check_premise_registry.py without --allow-unlinked.
    """
    rel = cfg.get("premise_registry") or ""
    if not rel:
        return {}
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "check_premise_registry",
        Path(__file__).resolve().parent / "check_premise_registry.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    data = json.loads((Path(root) / rel).read_text())
    proot = (Path(root) / cfg.get("premise_root", ".")).resolve()
    _errors, _warnings, summary = mod.check_registry(
        data, proot, allow_unlinked=True)
    return summary

def build(root=ROOT, scip_path=None, config=None):
    """Build the multidimensional graph. Returns a JSON-ready dict.

    `config` is None (auto-discover root/code-atlas.toml, else
    layout-agnostic defaults), a dict, or a config file path.
    """
    root = Path(root)
    cfg = load_config(root, config)
    nodes, edges, lines_index = {}, [], []
    rust_files = _glob_files(root, cfg["rust"], cfg)
    lean_files = _glob_files(root, cfg["lean"], cfg)
    manifest_index = _manifest_index(root, cfg)
    item_by_name = defaultdict(list)
    item_index = defaultdict(list)
    rust_rels = {str(p.relative_to(root)) for p in rust_files}
    file_text = {}

    def add_edge(src, dst, dimension, kind, precision, **extra):
        edge = {"src": src, "dst": dst, "dimension": dimension,
                "type": kind, "precision": precision}
        edge.update(extra)
        edges.append(edge)

    for lang, files in [("rust", rust_files), ("lean", lean_files)]:
        for path in files:
            rel = str(path.relative_to(root))
            text = path.read_text(errors="replace")
            file_text[rel] = text
            lines = text.splitlines()
            fid = nid("file", rel)
            crate = (_crate_for_rel(rel, manifest_index)
                     if lang == "rust" else "lean")
            nodes[fid] = {
                "id": fid, "kind": "file", "lang": lang,
                "name": path.name, "path": rel, "crate": crate,
                "lines": len(lines), "bytes": len(text.encode()),
                "sha256": hashlib.sha256(
                    path.read_bytes()).hexdigest()}
            for i, line in enumerate(lines, 1):
                lines_index.append({
                    "id": nid("line", f"{rel}:{i}:{line}"),
                    "path": rel, "line": i,
                    "hash": hashlib.sha256(line.encode()).hexdigest()[:16],
                    "tokens": [nid("tok", t) for t in TOKEN.findall(line)],
                    "text": line[:240]})
                match = (ITEM if lang == "rust" else THEOREM).match(line)
                if match:
                    kind, name = match.groups()
                    iid = nid("item", f"{rel}:{i}:{kind}:{name}")
                    nodes[iid] = {
                        "id": iid, "kind": kind, "lang": lang, "name": name,
                        "path": rel, "line": i, "crate": crate, "lines": 1}
                    add_edge(fid, iid, "D1_structure", "contains", "exact")
                    item_by_name[name].append(iid)
                    if lang == "rust":
                        item_crate, module = _module_parts(rel, crate)
                        item_index[(item_crate, tuple(module),
                                    name)].append(iid)
                if lang == "rust":
                    use = USE.match(line)
                    if use:
                        add_edge(fid, nid("use", use.group(1).strip()),
                                 "D2_declared", "imports_text",
                                 "declared-text",
                                 label=use.group(1).strip())
                    module_decl = re.match(
                        r"^\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+"
                        r"([A-Za-z_][A-Za-z0-9_]*)\s*;", line)
                    if module_decl:
                        parent = str(Path(rel).parent)
                        for candidate in (
                                f"{parent}/{module_decl.group(1)}.rs",
                                f"{parent}/{module_decl.group(1)}/mod.rs"):
                            if candidate in rust_rels:
                                add_edge(fid, nid("file", candidate),
                                         "D1_structure",
                                         "contains_module", "exact")
                                break

    # D2 declared: Cargo path dependencies (manifest = source of truth)
    workspace_deps = _workspace_dependency_map(root, cfg)
    crate_deps = []
    crate_paths = {}
    for manifest in _glob_files(root, ["**/Cargo.toml"], cfg):
        manifest_rel = str(manifest.relative_to(root))
        manifest_dir = str(Path(manifest_rel).parent)
        crate = manifest_index.get(
            manifest_dir, (_manifest_package(manifest),))[0]
        crate_paths.setdefault(crate, manifest_dir)
        manifest_text = manifest.read_text(errors="replace")
        for dep in parse_cargo_dependencies_detailed(
                manifest_text, workspace_deps,
                known_packages={pkg for pkg, _rel
                                in manifest_index.values()}):
            dep_name = dep["dep"]
            if dep["path"] is not None:
                target = (manifest.parent / dep["path"]).resolve()
                try:
                    target_rel = str(target.relative_to(
                        root.resolve()))
                except ValueError:
                    target_rel = None
                if target_rel in manifest_index:
                    dep_name = manifest_index[target_rel][0]
                    crate_paths.setdefault(dep_name, target_rel)
            crate_deps.append((crate, dep_name, dep["kind"]))
            add_edge(nid("crate", crate), nid("crate", dep_name),
                     "D2_declared", "cargo_dependency", "exact",
                     label=dep["label"], dep_kind=dep["kind"])
    for crate in sorted({c for dep in crate_deps for c in dep[:2]}):
        nodes.setdefault(nid("crate", crate), {
            "id": nid("crate", crate), "kind": "crate", "lang": "rust",
            "name": crate,
            "path": crate_paths.get(crate, crate),
            "crate": crate, "lines": 0})

    # D3 semantic: compiler-accurate SCIP when available, else
    # labelled approximate name references. Never both silently.
    scip_stats = None
    if scip_path and Path(scip_path).exists():
        documents = parse_scip(Path(scip_path).read_bytes())
        indexed_paths = {doc["path"] for doc in documents}
        definition_docs = defaultdict(set)
        for doc in documents:
            for occ in doc["occurrences"]:
                if occ["roles"] & ROLE_DEFINITION and not \
                        is_local_symbol(occ["symbol"]):
                    definition_docs[occ["symbol"]].add(doc["path"])
        # Symbols defined in several documents are per-target
        # symbols sharing one SCIP string (crate roots, main()):
        # scope their identity to the Cargo target, or impact
        # leaks across targets (measured: examples reached at
        # depth 1 from scoring.rs through main()/crate/).
        multi_def = {symbol for symbol, docs in definition_docs.items()
                     if len(docs) > 1}
        definitions = references = imports = 0
        ref_counts = Counter()
        for doc in documents:
            fid = nid("file", doc["path"])
            if fid not in nodes:
                continue
            for symbol, info in doc["symbols"].items():
                sid = symbol_node_id(symbol, doc["path"], multi_def,
                                     indexed_paths)
                nodes.setdefault(sid, {
                    "id": sid, "kind": "symbol", "lang": "rust",
                    "name": info["display_name"] or symbol,
                    "path": doc["path"], "crate": "",
                    "lines": 0, "symbol": symbol,
                    "local": is_local_symbol(symbol),
                    "target_scoped": symbol in multi_def,
                    "symbol_kind": info["kind"]})
                for rel in info["relationships"]:
                    if rel["symbol"]:
                        kind = ("implements" if rel["is_implementation"]
                                else "type_definition"
                                if rel["is_type_definition"]
                                else "relationship")
                        add_edge(sid, symbol_node_id(
                            rel["symbol"], doc["path"], multi_def,
                            indexed_paths),
                            "D3_semantic", kind, "compiler")
            for occ in doc["occurrences"]:
                sid = symbol_node_id(occ["symbol"], doc["path"],
                                     multi_def, indexed_paths)
                nodes.setdefault(sid, {
                    "id": sid, "kind": "symbol", "lang": "rust",
                    "name": occ["symbol"], "path": doc["path"],
                    "crate": "", "lines": 0, "symbol": occ["symbol"],
                    "local": is_local_symbol(occ["symbol"]),
                    "target_scoped": occ["symbol"] in multi_def})
                if occ["roles"] & ROLE_DEFINITION:
                    definitions += 1
                    add_edge(fid, sid, "D3_semantic", "defines",
                             "compiler", range=occ["range"])
                elif occ["roles"] & ROLE_IMPORT:
                    imports += 1
                    ref_counts[(fid, sid, "imports")] += 1
                else:
                    references += 1
                    ref_counts[(fid, sid, "references")] += 1
        for (fid, sid, kind), count in sorted(ref_counts.items()):
            add_edge(fid, sid, "D3_semantic", kind, "compiler",
                     count=count)
        indexed = {doc["path"] for doc in documents}
        local_nodes = [n for n in nodes.values()
                       if n["kind"] == "symbol" and n.get("local")]
        scip_stats = {
            "documents": len(documents), "definitions": definitions,
            "references": references, "imports": imports,
            "local_symbol_nodes_scoped": len(local_nodes),
            "multi_definition_symbols_scoped": len(multi_def),
            # e.g. cfg(kani)-gated files rust-analyzer does not index
            # under the default cfg: named, never silently absent.
            "rust_files_not_indexed": sorted(
                str(p.relative_to(root)) for p in rust_files
                if str(p.relative_to(root)) not in indexed)}
    else:
        # Precision-first approximate resolution.  The old name-only
        # scan linked every same-named call to every same-named item
        # (planted-truth precision 0) and counted calls inside
        # comments/strings.  This resolver strips comments/strings,
        # follows explicit `use` paths and aliases, resolves
        # qualified call paths, treats a same-file definition as
        # local, and emits no edge when resolution is ambiguous.
        # It is still labelled approximate: macros, trait method
        # dispatch, re-exports and cfg paths are not compiler truth.
        module_files = {}
        for other in rust_rels:
            oc, om = _module_parts(
                other, _crate_for_rel(other, manifest_index))
            module_files.setdefault((oc, tuple(om)), other)
        for rel, text in file_text.items():
            if not rel.endswith(".rs"):
                continue
            fid = nid("file", rel)
            crate, module = _module_parts(
                rel, _crate_for_rel(rel, manifest_index))
            clean = _strip_rust_comments_and_strings(text)
            aliases = {}
            use_statements = re.findall(
                r"^\s*(?:pub(?:\([^)]*\))?\s+)?use\s+(.*?);",
                clean, re.M | re.S)
            for statement in use_statements:
                for parts, alias in _expand_use_tree(statement):
                    if not alias:
                        continue
                    dst = _resolve_item_path(
                        parts, crate, module, item_index)
                    if dst is None and len(parts) >= 2:
                        # Module import/re-export, e.g.
                        # `pub use engine_verify::{scoring, verify}`:
                        # resolve to the module file itself, in any
                        # layout, via the (crate, module) file map.
                        dep_crate = parts[0].replace("_", "-")
                        candidate = module_files.get(
                            (dep_crate, tuple(parts[1:])))
                        if candidate:
                            dst = nid("file", candidate)
                    if dst and nodes.get(dst, {}).get("path") != rel:
                        aliases[alias] = dst
            # An explicit resolved import is itself dependency
            # evidence, including type-only uses with no call.
            seen = Counter(aliases.values())
            qualified = re.findall(
                r"(?<![\w.])([A-Za-z_][A-Za-z0-9_]*"
                r"(?:::[A-Za-z_][A-Za-z0-9_]*)+)", clean)
            for path_text in qualified:
                dst = _resolve_item_path(
                    path_text.split("::"), crate, module, item_index)
                if dst and nodes[dst]["path"] != rel:
                    seen[dst] += 1
            for alias, dst in aliases.items():
                # Type/value occurrences of an imported alias, not
                # only calls.  Shadowing remains possible, hence
                # the approximate label on the resulting edge.
                occurrences = len(re.findall(
                    rf"(?<![\w.]){re.escape(alias)}(?![\w])", clean))
                # Subtract the use declaration itself; it was
                # already counted once above.
                seen[dst] += max(0, occurrences - 1)
            for call in CALL.findall(clean):
                parts = call.split("::")
                dst = None
                if len(parts) > 1:
                    dst = _resolve_item_path(
                        parts, crate, module, item_index)
                elif parts[0] in aliases:
                    dst = aliases[parts[0]]
                # An unqualified, unimported name is not evidence of
                # an external reference, even if it is globally
                # unique: it may be a local, macro, or method.
                if dst and nodes[dst]["path"] != rel:
                    seen[dst] += 1
            for dst, count in seen.items():
                add_edge(fid, dst, "D3_semantic",
                         "references_resolved_approximate",
                         "approximate", count=count)

    # D3 declared Lean imports: `import Foo.Bar` resolves to the
    # unique in-repo file whose path suffix is Foo/Bar.lean.  Without
    # this, Lean-only projects (measured: succinctlabs/sp1-lean,
    # 0 Rust / 396 Lean) were islands: impact reached nothing.
    # External imports (Mathlib, Clean, ...) and ambiguous suffixes
    # emit no edge; precision stays declared-text because the Lean
    # search-path roots are not modelled.
    lean_by_module = defaultdict(list)
    for pth in lean_files:
        rel = str(pth.relative_to(root))
        parts = rel[:-len(".lean")].split("/")
        for start in range(len(parts)):
            lean_by_module[".".join(parts[start:])].append(rel)
    lean_import_edges = lean_imports_seen = 0
    for pth in lean_files:
        rel = str(pth.relative_to(root))
        clean = _strip_lean_comments_and_strings(file_text[rel])
        for match in re.finditer(
                r"(?m)^\s*(?:public\s+|private\s+)?import\s+"
                r"([A-Za-z_][\w.']*)", clean):
            lean_imports_seen += 1
            candidates = [c for c in lean_by_module.get(
                match.group(1), []) if c != rel]
            if len(candidates) == 1:
                add_edge(nid("file", rel), nid("file", candidates[0]),
                         "D3_semantic", "lean_import", "declared-text",
                         label=match.group(1))
                lean_import_edges += 1

    # D4 proof: card -> its Rust segment (path-exact), card -> Lean
    # files the card declares (canonical section / Proof: label).
    # Mere mentions are recorded in proof_mentions, never edges:
    # a contrast mention is not a proof link (measured FP).
    # Lean identity is the full relative path; basename lookup is
    # only unambiguous when the basename is unique in the project.
    lean_by_name = defaultdict(list)
    for pth in lean_files:
        lean_by_name[pth.name].append(str(pth.relative_to(root)))
    lean_names = {name: rels[0] for name, rels in lean_by_name.items()
                  if len(rels) == 1}
    proof_mentions = []
    card_records = []
    cards = (_glob_files(root, cfg["proof_cards"], cfg)
             if cfg["proof_links"] in ("cards", "both") else [])
    rust_by_stem = defaultdict(list)
    for rel in rust_rels:
        rust_by_stem[Path(rel).stem].append(rel)
    for card in cards:
        rel = str(card.relative_to(root))
        cid = nid("card", rel)
        nodes[cid] = {"id": cid, "kind": "proof_card", "lang": "md",
                      "name": card.name, "path": rel,
                      "crate": _crate_for_rel(rel, manifest_index),
                      "lines": 0}
        segment = rel.replace("/proof/", "/").rsplit(".md", 1)[0] + ".rs"
        if nid("file", segment) not in nodes and \
                cfg["proof_card_segment"] == "stem":
            same_stem = rust_by_stem.get(Path(rel).stem, [])
            segment = same_stem[0] if len(same_stem) == 1 else segment
        if nid("file", segment) in nodes:
            add_edge(cid, nid("file", segment), "D4_proof",
                     "certifies_segment", "exact")
        text = card.read_text(errors="replace")
        hash_match = re.search(
            r"Source SHA-256[^`\n]*`([0-9a-fA-F]{64})`", text)
        intended, mentions = parse_proof_links(text, lean_names)
        card_records.append({
            "card": rel,
            "segment": segment if nid("file", segment) in nodes else None,
            "recorded_source_sha256": (
                hash_match.group(1).lower() if hash_match else None),
            "lean_files": sorted(lean_names[name]
                                  for name in intended)})
        for name in sorted(intended):
            add_edge(cid, nid("file", lean_names[name]), "D4_proof",
                     "proof_card_links", "exact")
        for name in sorted(mentions):
            proof_mentions.append({"card": rel, "lean": lean_names[name],
                                   "kind": "mention_only"})

    # Stem proof links (generic projects without proof cards):
    # Rust `vec-methods.rs` <-> Lean `VecMethods.lean` by normalized
    # stem.  Name convention only: labelled approximate, and only
    # when the normalized stem is unique on both sides.
    stem_links = 0
    if cfg["proof_links"] in ("stem", "both"):
        def _norm_stem(stem):
            return re.sub(r"[^a-z0-9]", "", stem.lower())
        lean_by_stem = defaultdict(list)
        for pth in lean_files:
            lean_by_stem[_norm_stem(pth.stem)].append(
                str(pth.relative_to(root)))
        rust_by_norm = defaultdict(list)
        for rel in rust_rels:
            rust_by_norm[_norm_stem(Path(rel).stem)].append(rel)
        for stem, lean_rels in lean_by_stem.items():
            rust_rels_stem = rust_by_norm.get(stem, [])
            if len(lean_rels) == 1 and len(rust_rels_stem) == 1 \
                    and stem not in ("lib", "main", "mod", "test",
                                     "tests"):
                add_edge(nid("file", rust_rels_stem[0]),
                         nid("file", lean_rels[0]), "D4_proof",
                         "stem_proof_link", "approximate")
                stem_links += 1

    # Declared extraction pairs: exact as a declaration, not a proof
    # that the Lean file verifies the Rust file.  Unknown endpoints
    # fail loudly rather than silently shrinking coverage.
    declared_proof_links = 0
    lean_rels = {str(p.relative_to(root)) for p in lean_files}
    for pair in cfg["proof_link_pairs"]:
        rust_rel, lean_rel = (part.strip()
                              for part in pair.split(" -> "))
        if rust_rel not in rust_rels or lean_rel not in lean_rels:
            raise ValueError(
                "code-atlas config: proof_link_pairs endpoint not "
                f"in discovered scope: {pair!r}")
        add_edge(nid("file", rust_rel), nid("file", lean_rel),
                 "D4_proof", "declared_proof_link", "declared-text")
        declared_proof_links += 1

    # Inferred extraction links: strong evidence only, ambiguity
    # recorded with no edge.  Existing declared/stem/card pairs are
    # not duplicated under a weaker inferred label.
    existing_pairs = set()
    card_segment = {}
    card_lean = defaultdict(list)
    node_by_id = {n["id"]: n for n in nodes.values()}
    for edge in edges:
        if edge["dimension"] != "D4_proof":
            continue
        src = node_by_id.get(edge["src"], {})
        dst = node_by_id.get(edge["dst"], {})
        if src.get("kind") == "file" and dst.get("kind") == "file":
            existing_pairs.add((src["path"], dst["path"]))
        elif edge["type"] == "certifies_segment":
            card_segment[src.get("path")] = dst.get("path")
        elif edge["type"] == "proof_card_links":
            card_lean[src.get("path")].append(dst.get("path"))
    for card_rel, segment_rel in card_segment.items():
        for lean_rel in card_lean.get(card_rel, []):
            existing_pairs.add((segment_rel, lean_rel))
    extraction = infer_extraction_links(
        root, cfg, file_text, rust_rels, lean_rels, existing_pairs)
    for link in extraction["links"]:
        add_edge(nid("file", link["rust"]), nid("file", link["lean"]),
                 "D4_proof", "extraction_link_inferred",
                 link["precision"], evidence=link["evidence"],
                 matched_items=link["matched_items"],
                 match_count=link["match_count"])
    inferred_proof_links = len(extraction["links"])

    # Gap signals: textual, precision-labelled, never a
    # vulnerability claim.  A `sorry` in a test snapshot and one in
    # a shipped proof are different facts; path is always shown.
    gap_signals = _gap_signals(file_text)

    # Node features + deterministic projection coordinates.
    crates = sorted({n.get("crate", "") for n in nodes.values()})
    degree = Counter()
    degree_by_dim = defaultdict(Counter)
    degree_in_by_dim = defaultdict(Counter)
    degree_out_by_dim = defaultdict(Counter)
    for edge in edges:
        # Weighted by occurrence count where the edge carries one:
        # an unweighted degree erases reference multiplicity, and an
        # undirected degree cannot distinguish "referenced by many"
        # from "references many" — both measured weaknesses of the
        # pattern fingerprint (see docs/CODE_ATLAS.md).
        weight = edge.get("count", 1)
        degree[edge["src"]] += 1
        degree[edge["dst"]] += 1
        degree_by_dim[edge["src"]][edge["dimension"]] += weight
        degree_by_dim[edge["dst"]][edge["dimension"]] += weight
        degree_out_by_dim[edge["src"]][edge["dimension"]] += weight
        degree_in_by_dim[edge["dst"]][edge["dimension"]] += weight
    for node in nodes.values():
        hashed = int(node["id"].split(":")[1], 16)
        node["degree"] = degree[node["id"]]
        node["degree_by_dimension"] = dict(
            sorted(degree_by_dim[node["id"]].items()))
        node["degree_in_by_dimension"] = dict(
            sorted(degree_in_by_dim[node["id"]].items()))
        node["degree_out_by_dimension"] = dict(
            sorted(degree_out_by_dim[node["id"]].items()))
        node["features"] = {
            "size_log_lines": round(math.log1p(node.get("lines", 1)), 4),
            "layer": 0 if node["lang"] == "rust" else 1,
            "complexity_proxy": round(
                math.log1p(node.get("bytes", node.get("lines", 1))), 4),
            "impact_degree": degree[node["id"]],
            "risk_proxy": round(
                math.log1p(degree[node["id"]])
                * math.log1p(node.get("lines", 1)), 4),
        }
        node["xy"] = [round((hashed % 10000) / 100, 2),
                      round(((hashed // 10000) % 10000) / 100, 2)]
        node["crate_index"] = crates.index(node.get("crate", "")) \
            if node.get("crate", "") in crates else 0

    # D5 duplication: repeated contiguous blocks, not single lines.
    # Single-line repetition (derive attributes, assertions, simp)
    # was measured as a weak candidate signal; block repetition is
    # the compression candidate unit.  Signal only, never deletion.
    duplicates = _clone_candidates(lines_index)

    deviation = deviation_report(nodes, edges, crate_deps, cfg,
                                 gap_signals=gap_signals)
    baseline = None
    if cfg["audit_baseline"]:
        baseline_path = Path(cfg["audit_baseline"])
        if not baseline_path.is_absolute():
            baseline_path = root / baseline_path
        if not baseline_path.exists():
            raise ValueError(
                "code-atlas config: audit_baseline not found: "
                f"{cfg['audit_baseline']}")
        baseline = load_audit_baseline(baseline_path)
    security_audit = build_security_audit(
        nodes, edges, gap_signals, card_records, baseline)
    suggestions = (build_suggestions(
        nodes, edges, deviation, security_audit, duplicates)
        if cfg["suggestions"] else [])
    fuzz_plan = (build_fuzz_plan(
        nodes, edges, deviation, security_audit, card_records,
        file_text) if cfg["fuzz_plan"] else {
            "label": "guarded fuzz/property target plan disabled",
            "denominator_rust_files": 0, "harnesses_discovered": [],
            "targets": [], "targets_total": 0, "cap": 0,
            "execution": "disabled by config", "limits": []})
    stats = {
        "schema_version": ATLAS_SCHEMA_VERSION,
        "rust_files": len(rust_files), "lean_files": len(lean_files),
        "proof_cards": len(cards), "nodes": len(nodes),
        "edges": len(edges), "lines_indexed": len(lines_index),
        "items": sum(1 for n in nodes.values()
                     if n["kind"] not in ("file", "crate", "proof_card")),
        "edges_by_dimension": dict(sorted(Counter(
            e["dimension"] for e in edges).items())),
        "edges_by_precision": dict(sorted(Counter(
            e["precision"] for e in edges).items())),
        "proof_mentions_only": len(proof_mentions),
        "proof_declared_links": sum(
            1 for e in edges if e["type"] == "proof_card_links"),
        "cargo_dependencies_by_kind": dict(sorted(Counter(
            kind for _crate, _dep, kind in crate_deps).items())),
        "config_source": cfg["_source"],
        "project_name": cfg["name"],
        "stem_proof_links": stem_links,
        "declared_proof_links": declared_proof_links,
        "inferred_extraction_links": inferred_proof_links,
        "extraction_link_ambiguities": len(
            extraction["ambiguities"]),
        "extraction_configs_seen": extraction["configs_seen"],
        "proof_drift_cards": security_audit["proof_card_drift"][
            "drifted_count"],
        "security_audit_baseline": security_audit["baseline"][
            "status"],
        "unproven_suggestions": len(suggestions),
        "fuzz_targets": len(fuzz_plan["targets"]),
        "fuzz_targets_runnable": sum(
            1 for t in fuzz_plan["targets"] if t["runnable"]),
        "fuzz_harnesses_discovered": len(
            fuzz_plan["harnesses_discovered"]),
        "lean_import_edges": lean_import_edges,
        "lean_imports_seen": lean_imports_seen,
        "lean_imports_unresolved": lean_imports_seen
        - lean_import_edges,
        "ambiguous_lean_basenames": sum(
            1 for rels in lean_by_name.values() if len(rels) > 1),
        "scip": scip_stats,
        "semantic_precision": "compiler" if scip_stats else "approximate",
    }
    stats.update(premise_stats(root, cfg))
    return {"schema_version": ATLAS_SCHEMA_VERSION,
            "root": str(root), "config": {
                k: v for k, v in cfg.items() if not k.startswith("_")},
            "dimensions": DIMENSIONS,
            "nodes": sorted(nodes.values(), key=lambda n: n["id"]),
            "edges": edges, "lines": lines_index,
            "proof_mentions": proof_mentions,
            "extraction_links": extraction["links"],
            "extraction_link_ambiguities": extraction["ambiguities"],
            "security_audit": security_audit,
            "suggestions_unproven": suggestions,
            "fuzz_plan": fuzz_plan,
            "compression_candidates": duplicates,
            "deviation": deviation, "stats": stats}


def _sccs(graph):
    """Strongly connected components (Tarjan), deterministic order."""
    index, low, on_stack, stack, result = {}, {}, set(), [], []
    counter = [0]
    sys.setrecursionlimit(max(10000, len(graph) * 4 + 1000))

    def visit(node):
        index[node] = low[node] = counter[0]
        counter[0] += 1
        stack.append(node)
        on_stack.add(node)
        for nxt in sorted(graph.get(node, ())):
            if nxt not in index:
                visit(nxt)
                low[node] = min(low[node], low[nxt])
            elif nxt in on_stack:
                low[node] = min(low[node], index[nxt])
        if low[node] == index[node]:
            comp = []
            while True:
                member = stack.pop()
                on_stack.discard(member)
                comp.append(member)
                if member == node:
                    break
            if len(comp) > 1:
                result.append(sorted(comp))

    for node in sorted(graph):
        if node not in index:
            visit(node)
    return result


def _strip_lean_comments_and_strings(text):
    """Blank Lean -- / nested /- -/ comments and string contents.

    Without this, gap signals false-positive on prose such as
    "no sorry" in a file header (measured: 38 hits in 34 Mizan
    Lean files, all header prose).  Line breaks are preserved so
    reported line numbers stay exact.
    """
    out = []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("--", i):
            end = text.find("\n", i)
            end = n if end < 0 else end
            out.append(" " * (end - i))
            i = end
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            out.append("".join("\n" if c == "\n" else " "
                               for c in text[i:j]))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                elif text[j] == '"':
                    j += 1
                    break
                elif text[j] == "\n":
                    break
                else:
                    j += 1
            out.append("".join("\n" if c == "\n" else " "
                               for c in text[i:j]))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


# `sorry` is a proof term/tactic; a domain definition named sorry is
# excluded by the def/theorem/dot guards.  `admit` is only a gap in
# tactic position: measured on hardenedlinux/cedar-poo-spec, all 33
# bare-word hits were a domain function (`def admit`, `ledger.admit`,
# `simp [admit]`) and none was the admit tactic, so bare-word admit
# was precision 0 there.
_LEAN_GAP = re.compile(
    r"(?<!\.)(?<!def )(?<!theorem )\bsorry\b"
    r"|(?:(?m:^[ \t]*(?:[·|]\s*)?)|(?<=\bby )|(?<=; )|(?<=<;> ))"
    r"admit\b(?!\?)")
_LEAN_AXIOM = re.compile(r"^\s*axiom\s+([A-Za-z_][\w.]*)", re.M)
_RUST_UNSAFE = re.compile(r"\bunsafe\s*(\{|fn\b|impl\b|trait\b)")


def _gap_signals(file_text, cap=25):
    """Textual proof/safety gap signals with paths, capped examples.

    Precision is textual: comments/strings can false-positive, and
    a signal is not a vulnerability.  Counts are exact for the
    stated regex over the indexed files; judgement needs context
    (shipped proof vs test snapshot vs generated extraction).
    """
    out = {}
    for key, pattern, suffix in (
            ("lean_sorry_admit", _LEAN_GAP, ".lean"),
            ("lean_axiom_decl", _LEAN_AXIOM, ".lean"),
            ("rust_unsafe", _RUST_UNSAFE, ".rs")):
        hits = []
        for rel in sorted(file_text):
            if not rel.endswith(suffix):
                continue
            text = file_text[rel]
            if suffix == ".rs":
                text = _strip_rust_comments_and_strings(text)
            else:
                text = _strip_lean_comments_and_strings(text)
            for match in pattern.finditer(text):
                line_no = text.count("\n", 0, match.start()) + 1
                hits.append({"path": rel, "line": line_no,
                             "match": match.group(0).strip()[:40]})
        out[key] = {"count": len(hits),
                    "files": len({h["path"] for h in hits}),
                    "examples": hits[:cap],
                    "precision": "textual-signal"}
    return out


# ------------------------------------------------ extraction inference
# Hax/Aeneas/Charon relate Rust and Lean by generation.  The atlas
# may infer that relation only from strong textual evidence and
# must refuse ambiguity: a guessed proof link is worse than a named
# coverage gap, because impact and audit would inherit the guess.

_EXTRACTION_TOOLS = ("hax", "aeneas", "charon")
_GENERIC_ITEM_NAMES = {
    "main", "lib", "mod", "test", "tests", "new", "from", "into",
    "default", "clone", "fmt", "drop", "len", "is_empty", "get",
    "set", "run", "init", "check", "verify", "proof", "spec",
}


def _norm_item_name(name):
    return re.sub(r"[^a-z0-9]", "", name.lower())


def _declared_item_names(text, lang):
    """Distinctive declared item names, normalized for extraction.

    Rust fn/struct/enum/trait/type/const/static and Lean
    def/structure/inductive only.  Theorems are excluded: a theorem
    named after a function is a specification about it, not the
    extracted definition itself.
    """
    clean = (_strip_rust_comments_and_strings(text) if lang == "rust"
             else _strip_lean_comments_and_strings(text))
    pattern = ITEM if lang == "rust" else THEOREM
    allowed = ({"fn", "struct", "enum", "trait", "type", "const",
                "static"} if lang == "rust"
               else {"def", "structure", "inductive"})
    names = {}
    for line in clean.splitlines():
        match = pattern.match(line)
        if not match or match.group(1) not in allowed:
            continue
        raw = match.group(2).split(".")[-1]
        norm = _norm_item_name(raw)
        if len(norm) >= 4 and raw.lower() not in _GENERIC_ITEM_NAMES:
            names.setdefault(norm, raw)
    return names


def _extraction_fingerprints(text, lang):
    """Hax/Aeneas/Charon markers in headers, imports, attributes."""
    head = "\n".join(text.splitlines()[:160]).lower()
    whole = text.lower()
    found = []
    for tool in _EXTRACTION_TOOLS:
        markers = (
            f"generated by {tool}", f"generated with {tool}",
            f"{tool}-generated", f"import {tool}",
            f"use {tool}", f"{tool}_lib", f"{tool}::",
            f"#[{tool}", f"@{tool}")
        if any(marker in head or marker in whole
               for marker in markers):
            found.append(tool)
    return sorted(set(found))


def _resolve_unique_path(candidate, rels):
    candidate = candidate.strip().strip("`'\".,;:()[]{}")
    if candidate in rels:
        return candidate, []
    suffix = [rel for rel in rels
              if rel.endswith("/" + candidate)]
    if len(suffix) == 1:
        return suffix[0], []
    return None, sorted(suffix)


def _toml_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, list):
        for item in value:
            yield from _toml_strings(item)
    elif isinstance(value, dict):
        for item in value.values():
            yield from _toml_strings(item)


def infer_extraction_links(root, cfg, file_text, rust_rels, lean_rels,
                           existing_pairs=()):
    """Infer Rust->Lean extraction links, refusing ambiguity.

    Accepted evidence, strongest first:
    1. explicit Rust source path in the Lean header (declared-text);
    2. an extraction config (Charon.toml/hax.toml) naming both
       endpoints, plus at least two unique item matches;
    3. at least three globally-unique item-name matches, a tool
       fingerprint on either side, and a mutual unique best pair.
    A tie, a non-mutual best, or generic names alone emit no edge
    and are recorded as ambiguities/coverage gaps.
    """
    result = {"links": [], "ambiguities": [], "configs_seen": 0}
    if cfg.get("extraction_links", "infer") == "off":
        return result
    root = Path(root)
    existing = set(existing_pairs)
    accepted = {}

    def accept(rust_rel, lean_rel, precision, evidence, matched):
        if (rust_rel, lean_rel) in existing:
            return
        key = (rust_rel, lean_rel)
        old = accepted.get(key)
        if old is None:
            accepted[key] = {
                "rust": rust_rel, "lean": lean_rel,
                "precision": precision,
                "evidence": sorted(set(evidence)),
                "matched_items": sorted(set(matched)),
                "match_count": len(set(matched))}
        else:
            # Merge evidence; never let a weaker later inference
            # erase a stronger explicit declaration.
            if precision == "declared-text":
                old["precision"] = "declared-text"
            old["evidence"] = sorted(
                set(old["evidence"]) | set(evidence))
            old["matched_items"] = sorted(
                set(old["matched_items"]) | set(matched))
            old["match_count"] = len(old["matched_items"])

    # 1. Explicit generated-from/source path in Lean header.
    explicit_pairs = set()
    for lean_rel in sorted(lean_rels):
        head = "\n".join(file_text[lean_rel].splitlines()[:160])
        for candidate in re.findall(
                r"(?<![\w./-])((?:[\w.-]+/)*[\w.-]+\.rs)\b", head):
            # Only paths presented as source/generated-from evidence,
            # not every Rust filename mentioned in prose.
            line = next((ln for ln in head.splitlines()
                         if candidate in ln), "").lower()
            if not any(word in line for word in (
                    "generated", "source", "extracted", "translated",
                    "hax", "aeneas", "charon")):
                continue
            resolved, ambiguous = _resolve_unique_path(
                candidate, rust_rels)
            if resolved:
                explicit_pairs.add((resolved, lean_rel))
                accept(resolved, lean_rel, "declared-text",
                       ["explicit_source_path_in_lean_header"], [])
            elif ambiguous:
                result["ambiguities"].append({
                    "kind": "explicit_source_path_ambiguous",
                    "lean": lean_rel, "candidate": candidate,
                    "rust_candidates": ambiguous,
                    "action": "no_edge_emitted"})

    # Extraction configs naming endpoints (inert TOML text only).
    config_pairs = defaultdict(list)
    config_files = _glob_files(
        root, ["**/Charon.toml", "**/charon.toml", "**/hax.toml",
               "**/.hax.toml"], cfg)
    result["configs_seen"] = len(config_files)
    for config_path in config_files:
        config_rel = str(config_path.relative_to(root))
        try:
            parsed = tomllib.loads(
                config_path.read_text(errors="replace"))
        except tomllib.TOMLDecodeError:
            result["ambiguities"].append({
                "kind": "extraction_config_unparseable",
                "config": config_rel, "action": "no_edge_emitted"})
            continue
        strings = list(_toml_strings(parsed))
        rust_hits, lean_hits = set(), set()
        for value in strings:
            for candidate in re.findall(
                    r"((?:[\w.-]+/)*[\w.-]+\.(?:rs|lean))\b", value):
                rels = rust_rels if candidate.endswith(".rs") \
                    else lean_rels
                resolved, _amb = _resolve_unique_path(candidate, rels)
                if resolved:
                    (rust_hits if candidate.endswith(".rs")
                     else lean_hits).add(resolved)
        for rust_rel in rust_hits:
            for lean_rel in lean_hits:
                config_pairs[(rust_rel, lean_rel)].append(
                    f"extraction_config:{config_rel}")

    # Globally unique distinctive item names on each side.
    rust_items = {rel: _declared_item_names(file_text[rel], "rust")
                  for rel in rust_rels}
    lean_items = {rel: _declared_item_names(file_text[rel], "lean")
                  for rel in lean_rels}
    rust_name_files = defaultdict(set)
    lean_name_files = defaultdict(set)
    for rel, names in rust_items.items():
        for norm in names:
            rust_name_files[norm].add(rel)
    for rel, names in lean_items.items():
        for norm in names:
            lean_name_files[norm].add(rel)
    unique_rust = {rel: {n: raw for n, raw in names.items()
                         if len(rust_name_files[n]) == 1}
                   for rel, names in rust_items.items()}
    unique_lean = {rel: {n: raw for n, raw in names.items()
                         if len(lean_name_files[n]) == 1}
                   for rel, names in lean_items.items()}

    # Inverted index over globally unique names: candidate pairs
    # are found through shared names, not an O(rust x lean) scan,
    # so inference stays usable on thousand-file projects.
    candidates = defaultdict(list)
    for norm, rust_files in rust_name_files.items():
        lean_files = lean_name_files.get(norm, ())
        if len(rust_files) == 1 and len(lean_files) == 1:
            candidates[(next(iter(rust_files)),
                        next(iter(lean_files)))].append(norm)
    candidates = {pair: sorted(names)
                  for pair, names in candidates.items()}

    # 2. Config naming both endpoints + >=2 unique matches.
    for pair, evidence in sorted(config_pairs.items()):
        matched = candidates.get(pair, [])
        if len(matched) >= 2:
            accept(pair[0], pair[1], "approximate",
                   evidence + ["unique_item_matches>=2"],
                   [unique_rust[pair[0]][n] for n in matched])
        else:
            result["ambiguities"].append({
                "kind": "extraction_config_without_item_support",
                "rust": pair[0], "lean": pair[1],
                "match_count": len(matched),
                "action": "no_edge_emitted"})

    # 3. Mutual unique best, >=3 matches, tool fingerprint.
    by_lean = defaultdict(list)
    by_rust = defaultdict(list)
    for (rust_rel, lean_rel), matched in candidates.items():
        if len(matched) >= 3:
            by_lean[lean_rel].append((len(matched), rust_rel))
            by_rust[rust_rel].append((len(matched), lean_rel))

    def unique_best(rows):
        if not rows:
            return None
        rows = sorted(rows, reverse=True)
        if len(rows) > 1 and rows[0][0] == rows[1][0]:
            return None
        return rows[0][1]

    for lean_rel, rows in sorted(by_lean.items()):
        best_rust = unique_best(rows)
        if best_rust is None:
            result["ambiguities"].append({
                "kind": "item_match_tie_for_lean",
                "lean": lean_rel,
                "rust_candidates": sorted(r for _n, r in rows),
                "match_counts": {r: n for n, r in rows},
                "action": "no_edge_emitted"})
            continue
        if unique_best(by_rust[best_rust]) != lean_rel:
            result["ambiguities"].append({
                "kind": "item_match_not_mutual_best",
                "lean": lean_rel, "rust": best_rust,
                "action": "no_edge_emitted"})
            continue
        tools = sorted(set(
            _extraction_fingerprints(file_text[best_rust], "rust")
            + _extraction_fingerprints(file_text[lean_rel], "lean")))
        if not tools:
            result["ambiguities"].append({
                "kind": "item_matches_without_tool_fingerprint",
                "lean": lean_rel, "rust": best_rust,
                "match_count": len(candidates[(best_rust, lean_rel)]),
                "action": "no_edge_emitted"})
            continue
        matched = candidates[(best_rust, lean_rel)]
        accept(best_rust, lean_rel, "approximate",
               [f"tool_fingerprint:{tool}" for tool in tools]
               + ["unique_item_matches>=3", "mutual_unique_best"],
               [unique_rust[best_rust][n] for n in matched])

    # Raw name overlap that failed global uniqueness is ambiguity,
    # not silence: identical extracted names in two Lean files is
    # exactly the tie case the unique-name rule exists to refuse.
    for lean_rel in sorted(lean_rels):
        if any(pair[1] == lean_rel for pair in accepted):
            continue
        raw_by_rust = defaultdict(set)
        for norm in lean_items[lean_rel]:
            for rust_rel in rust_name_files.get(norm, ()):
                raw_by_rust[rust_rel].add(norm)
        raw_rows = [(rust_rel, sorted(raw))
                    for rust_rel, raw in sorted(raw_by_rust.items())
                    if len(raw) >= 3]
        if raw_rows and not by_lean.get(lean_rel):
            result["ambiguities"].append({
                "kind": "item_names_not_globally_unique",
                "lean": lean_rel,
                "rust_candidates": [r for r, _raw in raw_rows],
                "raw_match_counts": {
                    r: len(raw) for r, raw in raw_rows},
                "action": "no_edge_emitted"})

    result["links"] = [accepted[key] for key in sorted(accepted)]
    return result


# --------------------------------------------------- security audit
# Measured textual signals and hash drift only.  Unsafe/sorry/axiom
# counts are review surface with denominators, never vulnerability
# claims; drift means recorded hash != current hash, nothing more.

def load_audit_baseline(path):
    """Load {relpath: sha256} or {"files": {relpath: sha256}}."""
    data = json.loads(Path(path).read_text())
    files = data.get("files", data) if isinstance(data, dict) else None
    if not isinstance(files, dict) or not all(
            isinstance(k, str) and isinstance(v, str)
            and re.fullmatch(r"[0-9a-fA-F]{64}", v)
            for k, v in files.items()):
        raise ValueError(
            "audit baseline must map paths to SHA-256 hashes")
    return {k: v.lower() for k, v in files.items()}


def audit_baseline_document(data):
    """Current file hashes as a baseline document (explicit write)."""
    return {"schema": 1, "files": {
        n["path"]: n["sha256"] for n in data["nodes"]
        if n["kind"] == "file" and n.get("sha256")}}


def _linked_rust_lean_pairs(nodes, edges):
    by_id = {n["id"]: n for n in nodes.values()} \
        if isinstance(nodes, dict) else {n["id"]: n for n in nodes}
    pairs, card_segment, card_lean = set(), {}, defaultdict(list)
    for edge in edges:
        if edge["dimension"] != "D4_proof":
            continue
        src, dst = by_id.get(edge["src"], {}), by_id.get(edge["dst"], {})
        if src.get("lang") == "rust" and dst.get("lang") == "lean":
            pairs.add((src["path"], dst["path"]))
        elif edge["type"] == "certifies_segment":
            card_segment[src.get("path")] = dst.get("path")
        elif edge["type"] == "proof_card_links":
            card_lean[src.get("path")].append(dst.get("path"))
    for card, segment in card_segment.items():
        for lean_rel in card_lean.get(card, []):
            pairs.add((segment, lean_rel))
    return pairs


def build_security_audit(nodes, edges, gap_signals, card_records,
                         baseline=None):
    node_list = list(nodes.values()) if isinstance(nodes, dict) \
        else list(nodes)
    by_path = {n["path"]: n for n in node_list if n["kind"] == "file"}
    rust_files = [n for n in node_list
                  if n["kind"] == "file" and n["lang"] == "rust"]
    lean_files = [n for n in node_list
                  if n["kind"] == "file" and n["lang"] == "lean"]

    drifted, matched_cards, unchecked_cards = [], 0, []
    for record in card_records:
        segment = record.get("segment")
        recorded = record.get("recorded_source_sha256")
        if not segment or not recorded or segment not in by_path:
            unchecked_cards.append(record["card"])
            continue
        current = by_path[segment].get("sha256")
        if current == recorded:
            matched_cards += 1
        else:
            drifted.append({
                "card": record["card"], "segment": segment,
                "recorded_source_sha256": recorded,
                "current_source_sha256": current,
                "lean_files": record.get("lean_files", []),
                "meaning": "source changed since card classification; "
                           "proof correspondence must be re-read, "
                           "not assumed stale or valid"})

    def signal(key, denominator_files, denominator_lines):
        raw = (gap_signals or {}).get(key, {})
        count = raw.get("count", 0)
        examples = raw.get("examples", [])
        per_file = Counter(e["path"] for e in examples)
        return {
            "count": count, "files": raw.get("files", 0),
            "denominator_files": denominator_files,
            "denominator_lines": denominator_lines,
            "per_1000_lines": round(
                1000 * count / denominator_lines, 6)
            if denominator_lines else None,
            "examples_capped": examples,
            "examples_capped_at": len(examples),
            "precision": "textual-signal",
            "claim": "review surface only; not a vulnerability"}

    rust_lines = sum(n.get("lines", 0) for n in rust_files)
    lean_lines = sum(n.get("lines", 0) for n in lean_files)
    signals = {
        "rust_unsafe": signal("rust_unsafe", len(rust_files),
                              rust_lines),
        "lean_sorry_admit": signal("lean_sorry_admit",
                                   len(lean_files), lean_lines),
        "lean_axiom_decl": signal("lean_axiom_decl",
                                  len(lean_files), lean_lines),
    }

    pairs = _linked_rust_lean_pairs(node_list, edges)
    if baseline is None:
        baseline_report = {
            "status": "not_declared",
            "meaning": "no hash baseline declared; card-hash drift "
                       "above is the only drift measurement"}
    else:
        current = {path: n["sha256"] for path, n in by_path.items()
                   if n.get("sha256")}
        changed = sorted(p for p in current
                         if p in baseline and baseline[p] != current[p])
        added = sorted(p for p in current if p not in baseline)
        removed = sorted(p for p in baseline if p not in current)
        unchanged = sorted(p for p in current
                           if baseline.get(p) == current[p])
        changed_set, unchanged_set = set(changed), set(unchanged)
        code_changed_proof_unchanged = [
            {"rust": r, "lean": l} for r, l in sorted(pairs)
            if r in changed_set and l in unchanged_set]
        proof_changed_code_unchanged = [
            {"rust": r, "lean": l} for r, l in sorted(pairs)
            if l in changed_set and r in unchanged_set]
        both_changed = [
            {"rust": r, "lean": l} for r, l in sorted(pairs)
            if r in changed_set and l in changed_set]
        baseline_report = {
            "status": "declared",
            "baseline_files": len(baseline),
            "current_files": len(current),
            "changed": changed, "added": added, "removed": removed,
            "unchanged_count": len(unchanged),
            "linked_pairs": len(pairs),
            "code_changed_proof_unchanged":
                code_changed_proof_unchanged,
            "proof_changed_code_unchanged":
                proof_changed_code_unchanged,
            "both_changed": both_changed,
            "meaning": "hash comparison only; a changed file with an "
                       "unchanged linked proof is a re-verification "
                       "candidate, not proof of invalidity"}

    return {
        "label": "measured textual signals and hash drift; "
                 "not a vulnerability audit",
        "denominators": {
            "rust_files": len(rust_files), "rust_lines": rust_lines,
            "lean_files": len(lean_files), "lean_lines": lean_lines,
            "proof_cards": len(card_records),
            "linked_rust_lean_pairs": len(pairs)},
        "signals": signals,
        "proof_card_drift": {
            "cards_checked": matched_cards + len(drifted),
            "matched": matched_cards,
            "drifted_count": len(drifted),
            "drifted": drifted,
            "unchecked_cards": unchecked_cards,
            "unchecked_count": len(unchecked_cards)},
        "baseline": baseline_report,
    }


# ------------------------------------------- guarded suggestions
# A suggestion is explicitly unproven.  It lives outside edges,
# deviation, and proof coverage, and may be accepted only through
# the named gates.  Generating a suggestion changes no claim.

_SUGGESTION_GATES = [
    "human_or_model_review_of_evidence",
    "lean_build_no_sorryAx_where_lean_claimed",
    "rust_tests_and_equivalence_where_code_claimed",
    "fuzz_or_property_tests_where_edge_cases_claimed",
    "proof_map_and_organization_gates_where_cards_claimed",
]


def build_suggestions(nodes, edges, deviation, security_audit,
                      compression_candidates, cap=50):
    node_list = list(nodes.values()) if isinstance(nodes, dict) \
        else list(nodes)
    suggestions = []

    def add(kind, target, rationale, evidence):
        suggestions.append({
            "kind": kind, "target": target,
            "status": "unproven_suggestion",
            "claimed_as_proven": False,
            "rationale": rationale, "evidence": evidence,
            "acceptance_gates": list(_SUGGESTION_GATES)})

    for path in deviation.get("rust_files_without_proof_card", []):
        add("propose_proof_card", path,
            "Rust file has no certifying proof card in scope; "
            "draft one only after reading the segment and naming "
            "its correspondence level and gap honestly.",
            {"rust_file": path})
    for path in deviation.get("lean_files_without_proof_link", []):
        add("propose_declared_proof_link_review", path,
            "Lean file has no proof link in scope; declare a pair "
            "only from extraction/card evidence, never from name "
            "resemblance alone.",
            {"lean_file": path})
    for drift in security_audit["proof_card_drift"]["drifted"]:
        add("reverify_drifted_proof_card", drift["segment"],
            "Recorded source hash differs from current source; "
            "re-read segment and proof before renewing the card.",
            {"card": drift["card"], "lean_files": drift["lean_files"]})
    baseline = security_audit.get("baseline", {})
    for pair in baseline.get("code_changed_proof_unchanged", []):
        add("reverify_changed_code_unchanged_proof", pair["rust"],
            "Rust hash changed since baseline while linked Lean "
            "hash did not; re-run extraction/proof gates.",
            pair)
    signal_actions = {
        "rust_unsafe": (
            "propose_unsafe_boundary_fuzz_cases",
            "Unsafe review surface: propose boundary/property/fuzz "
            "cases for the exact unsafe blocks; count alone does "
            "not show a bug."),
        "lean_sorry_admit": (
            "propose_sorry_closure_review",
            "Unfinished-proof signal: propose closing, removing, "
            "or explicitly scoping each sorry/admit; context "
            "decides whether it is shipped proof or snapshot."),
        "lean_axiom_decl": (
            "propose_axiom_inventory_review",
            "Declared-assumption signal: propose an axiom inventory "
            "with scope and justification for each declaration."),
    }
    for key, (kind, rationale) in signal_actions.items():
        signal = security_audit["signals"][key]
        files = sorted({e["path"] for e in signal["examples_capped"]})
        for path in files:
            add(kind, path, rationale,
                {"signal": key, "total_count": signal["count"],
                 "total_files": signal["files"],
                 "denominator_files": signal["denominator_files"]})
    for candidate in compression_candidates[:10]:
        add("propose_gated_compression_review",
            candidate.get("example", ""),
            "Repeated block is a compression candidate only; "
            "accept a refactor only through impact, tests, "
            "equivalence/fuzz, and Lean spec preservation where a "
            "semantic model exists.",
            {"count": candidate.get("count"),
             "saved_lines_upper_bound": candidate.get("saved_lines"),
             "examples": candidate.get("examples", [])})
    # Deterministic priority: drift/reverify first, then cards,
    # links, signals, compression.  Cap is reported by stats count
    # of the returned list; callers must not read absence beyond
    # the cap as absence of gaps (deviation/audit stay complete).
    priority = {
        "reverify_drifted_proof_card": 0,
        "reverify_changed_code_unchanged_proof": 1,
        "propose_proof_card": 2,
        "propose_declared_proof_link_review": 3,
    }
    suggestions.sort(key=lambda s: (
        priority.get(s["kind"], 4), s["kind"], s["target"]))
    return suggestions[:cap]


# -------------------------------------- guarded fuzz/property layer
# The atlas chooses *where* to attack; existing property/adversarial
# test harnesses do the attacking.  A plan is a ranked, evidence-
# carrying proposal (never proof coverage).  Execution is explicit
# (--run-fuzz) and allowlisted: only `cargo test -p <crate> --test
# <stem> --locked` for a discovered proptest/adversarial/fuzz/
# property test target may run, with no shell and a hard timeout.
# A passing bounded run means "no counterexample found in this run",
# never "proven"; a failing run is a counterexample/regression
# signal for triage, not by itself a proof flaw.  Proof weakness is
# reported separately from code risk: sorry/axiom in a linked Lean
# file, proof-card hash drift, code changed while its linked proof
# did not, a missing proof card, or no linked Lean file at all.
# Those are textual/hash/coverage signals with named limits; none
# of them proves a theorem false.

_FUZZ_HARNESS_TOKENS = ("proptest", "adversarial", "fuzz", "property")
# Heavy/ignored measurement suites are never auto-run: a guarded
# fuzz round must stay bounded and must not grind a provider or a
# seed space by accident.
_FUZZ_EXCLUDED_TOKENS = ("seed_grinding", "k6d")
_FUZZ_GATES = [
    "explicit_run_opt_in",
    "allowlisted_cargo_test_harness_only",
    "no_shell_hard_timeout",
    "result_linked_to_target_and_proof_signals",
    "bounded_pass_is_not_proof",
    "failure_requires_triage_before_any_claim",
]


def _fuzz_harnesses(node_list, file_text):
    """Discover existing property/adversarial cargo test targets.

    A harness is a discovered `tests/<stem>.rs` whose stem names a
    property/adversarial/fuzz suite or whose text uses `proptest!`.
    Discovery reads text only; nothing is executed here.
    """
    harnesses = []
    for node in node_list:
        if node["kind"] != "file" or node["lang"] != "rust":
            continue
        path = node["path"]
        parts = Path(path).parts
        if "tests" not in parts or not path.endswith(".rs"):
            continue
        stem = Path(path).stem
        if any(tok in stem for tok in _FUZZ_EXCLUDED_TOKENS):
            continue
        text = (file_text or {}).get(path, "")
        if not (any(tok in stem for tok in _FUZZ_HARNESS_TOKENS)
                or "proptest!" in text):
            continue
        crate = node.get("crate", "")
        if not crate:
            continue
        harnesses.append({
            "path": path, "crate": crate, "test_target": stem,
            "command": ["cargo", "test", "-p", crate,
                        "--test", stem, "--locked"],
            "precision": "discovered-existing-harness"})
    return sorted(harnesses, key=lambda h: h["path"])


def _harness_for(path, crate, harnesses):
    """Best existing harness for a target, or None (never invented).

    A stem-token overlap with the target file is required
    (scoring -> proptest_scoring): a same-crate suite with no
    token relation is not claimed as coverage for this file,
    because linking its result to the target would overstate
    what the run exercised.  Same crate breaks overlap ties.
    """
    stem_tokens = {t for t in re.split(r"[^a-z0-9]+",
                                       Path(path).stem.lower()) if t}
    best, best_key = None, None
    for harness in harnesses:
        harness_tokens = {t for t in re.split(
            r"[^a-z0-9]+", harness["test_target"].lower()) if t}
        # Generic suite words do not link a target: adversarial.rs
        # is not covered by shortcut_gate_adversarial merely
        # because both names contain "adversarial".
        overlap = len((stem_tokens & harness_tokens)
                      - set(_FUZZ_HARNESS_TOKENS))
        same_crate = harness["crate"] == crate
        if not overlap:
            continue
        key = (same_crate, overlap, harness["path"])
        if best_key is None or key > best_key:
            best, best_key = harness, key
    return best


def build_fuzz_plan(nodes, edges, deviation, security_audit,
                    card_records, file_text, cap=50):
    """Ranked guarded fuzz targets from impact + risk + proof gaps.

    Score components are shown separately and are a declared
    triage ordering, not a measured probability of a bug:
    impact (reverse reachability depth 2, files + proof cards),
    code risk (unsafe textual signal, size), and proof weakness
    (drift / changed-code-unchanged-proof / linked sorry / linked
    axiom / missing card / unchecked card / no linked Lean).
    """
    node_list = list(nodes.values()) if isinstance(nodes, dict) \
        else list(nodes)
    by_path = {n["path"]: n for n in node_list if n["kind"] == "file"}
    rust_files = [n for n in node_list
                   if n["kind"] == "file" and n["lang"] == "rust"
                   and "/tests/" not in "/" + n["path"]]
    harnesses = _fuzz_harnesses(node_list, file_text)
    pairs = _linked_rust_lean_pairs(node_list, edges)
    lean_by_rust = defaultdict(list)
    for rust_rel, lean_rel in sorted(pairs):
        lean_by_rust[rust_rel].append(lean_rel)
    card_by_segment = {}
    for record in card_records or []:
        if record.get("segment"):
            card_by_segment[record["segment"]] = record
    drifted = {d["segment"]: d for d in
               security_audit["proof_card_drift"]["drifted"]}
    baseline = security_audit.get("baseline", {})
    changed_unchanged = {p["rust"] for p in
                         baseline.get(
                             "code_changed_proof_unchanged", [])}
    signals = security_audit.get("signals", {})

    def signal_paths(key):
        return Counter(e["path"] for e in
                       signals.get(key, {}).get("examples_capped", []))

    unsafe_by_path = signal_paths("rust_unsafe")
    sorry_by_path = signal_paths("lean_sorry_admit")
    axiom_by_path = signal_paths("lean_axiom_decl")
    uncarded = set(deviation.get("rust_files_without_proof_card", []))
    partial = {"nodes": node_list, "edges": edges}

    targets = []
    for node in rust_files:
        path = node["path"]
        rows = impact(partial, path, depth=2)
        impact_files = sorted({r["path"] for r in rows
                               if r["kind"] == "file"
                               and r["depth"] > 0})
        impact_files_depth1 = sorted({r["path"] for r in rows
                                      if r["kind"] == "file"
                                      and r["depth"] == 1})
        impact_cards = sorted({r["path"] for r in rows
                               if r["kind"] == "proof_card"})
        linked_lean = lean_by_rust.get(path, [])
        record = card_by_segment.get(path)
        proof_signals = []
        if path in drifted:
            proof_signals.append({
                "kind": "proof_card_hash_drift",
                "card": drifted[path]["card"],
                "lean_files": drifted[path]["lean_files"],
                "meaning": "source changed since card "
                           "classification; correspondence must be "
                           "re-read, not assumed broken or valid"})
        if path in changed_unchanged:
            proof_signals.append({
                "kind": "code_changed_proof_unchanged",
                "lean_files": linked_lean,
                "meaning": "re-verification candidate from hash "
                           "baseline; not proof of invalidity"})
        for lean_rel in linked_lean:
            if sorry_by_path.get(lean_rel):
                proof_signals.append({
                    "kind": "linked_lean_sorry_admit_signal",
                    "lean_file": lean_rel,
                    "examples_capped_count":
                        sorry_by_path[lean_rel],
                    "meaning": "unfinished-proof textual signal in "
                               "linked Lean; context decides "
                               "shipped proof vs snapshot"})
            if axiom_by_path.get(lean_rel):
                proof_signals.append({
                    "kind": "linked_lean_axiom_signal",
                    "lean_file": lean_rel,
                    "examples_capped_count":
                        axiom_by_path[lean_rel],
                    "meaning": "declared-assumption textual signal; "
                               "scope must be inventoried, an axiom "
                               "is not automatically a flaw"})
        if path in uncarded:
            proof_signals.append({
                "kind": "no_proof_card_in_scope",
                "meaning": "coverage gap: no certifying card "
                           "names this segment's correspondence "
                           "level or gap"})
        elif record is not None and not record.get(
                "recorded_source_sha256"):
            proof_signals.append({
                "kind": "proof_card_unchecked_no_source_hash",
                "card": record["card"],
                "meaning": "card exists but drift cannot be "
                           "checked without a recorded source hash"})
        if not linked_lean:
            proof_signals.append({
                "kind": "no_linked_lean_file",
                "meaning": "coverage gap: no declared/stem/"
                           "inferred Lean link for this segment"})
        unsafe_count = unsafe_by_path.get(path, 0)
        # Input surface: parsers/decoders/answer handling are where
        # generated cases can actually reach a counterexample.
        # Distinct-token presence only; a triage signal, not proof
        # that the file is reachable from untrusted input.
        text_lower = (file_text or {}).get(path, "").lower()
        input_tokens = [tok for tok in (
            "parse", "decode", "from_json", "answer", "prompt",
            "input", "custom", "noise", "distort", "read_")
            if tok in text_lower]
        harness = _harness_for(path, node.get("crate", ""), harnesses)
        harness_overlap = 0
        if harness is not None:
            stem_tokens = {t for t in re.split(
                r"[^a-z0-9]+", Path(path).stem.lower()) if t}
            harness_tokens = {t for t in re.split(
                r"[^a-z0-9]+", harness["test_target"].lower()) if t}
            harness_overlap = len(
                (stem_tokens & harness_tokens)
                - set(_FUZZ_HARNESS_TOKENS))
        # Facades/entry points/examples are poor fuzz targets even
        # when their conservative impact closure is huge: generated
        # cases belong at the library surface they re-export.
        surface_penalty = (
            -15 if "/examples/" in "/" + path else
            -10 if Path(path).stem in ("main", "lib") else 0)
        components = {
            # Log scale + direct dependents first: the depth-2
            # conservative closure saturates (measured: nearly
            # every Mizan file reached the old linear cap), so a
            # linear count stopped discriminating targets.
            "impact": min(24, round(
                5 * math.log1p(len(impact_files_depth1))
                + 2 * math.log1p(len(impact_files))
                + 2 * math.log1p(len(impact_cards)))),
            "code_risk": min(30, 15 * unsafe_count)
            + min(10, int(math.log1p(node.get("lines", 0)))),
            "input_surface": min(15, 3 * len(input_tokens)),
            "harness_relevance": 10 if harness_overlap else 0,
            "surface_penalty": surface_penalty,
            "proof_weakness": sum({
                "proof_card_hash_drift": 35,
                "code_changed_proof_unchanged": 30,
                "linked_lean_sorry_admit_signal": 30,
                "linked_lean_axiom_signal": 15,
                "no_proof_card_in_scope": 20,
                "proof_card_unchecked_no_source_hash": 10,
                "no_linked_lean_file": 5,
            }[s["kind"]] for s in proof_signals),
        }
        reasons = []
        if impact_files or impact_cards:
            reasons.append(
                f"impact depth2 reaches {len(impact_files)} files "
                f"and {len(impact_cards)} proof cards")
        if unsafe_count:
            reasons.append(
                f"{unsafe_count} unsafe textual signal(s) "
                "(examples capped; review surface, not a bug)")
        reasons.extend(s["kind"] for s in proof_signals)
        if harness is None:
            reasons.append("no existing property/adversarial "
                           "harness discovered for this target")
        targets.append({
            "target": path, "crate": node.get("crate", ""),
            "status": "guarded_fuzz_target_unproven",
            "claimed_as_proven": False,
            "priority_score": sum(components.values()),
            "score_components": components,
            "reasons": reasons,
            "impact_files_depth1": impact_files_depth1,
            "impact_files_depth2": impact_files,
            "input_surface_tokens": input_tokens,
            "impact_proof_cards": impact_cards,
            "linked_lean_files": linked_lean,
            "proof_card": record["card"] if record else None,
            "proof_weakness_signals": proof_signals,
            "unsafe_signal_examples_capped": unsafe_count,
            "harness": harness,
            "runnable": harness is not None,
            "acceptance_gates": list(_FUZZ_GATES)})
    targets.sort(key=lambda t: (-t["priority_score"], t["target"]))
    return {
        "label": "guarded fuzz/property target plan; ranked "
                 "triage proposal, not proof coverage and not a "
                 "bug probability",
        "denominator_rust_files": len(rust_files),
        "harnesses_discovered": harnesses,
        "targets": targets[:cap],
        "targets_total": len(targets),
        "cap": cap,
        "execution": "not_run_by_default; --run-fuzz executes only "
                     "allowlisted discovered cargo-test harnesses",
        "limits": [
            "score is a declared triage ordering, not measured "
            "bug probability",
            "unsafe/sorry/axiom are textual signals with capped "
            "examples; context decides meaning",
            "drift/coverage signals do not prove a theorem false",
            "a bounded passing run finds no counterexample in "
            "that run; it is not a proof",
            "targets without a discovered harness are proposals "
            "only and are never executed by invention"]}


def _validate_fuzz_command(command):
    """Allowlist: cargo test -p <crate> --test <stem> --locked."""
    if not (isinstance(command, list) and len(command) == 7
            and command[0] == "cargo" and command[1] == "test"
            and command[2] == "-p" and command[4] == "--test"
            and command[6] == "--locked"
            and re.fullmatch(r"[A-Za-z0-9_-]+", command[3])
            and re.fullmatch(r"[A-Za-z0-9_-]+", command[5])
            and not any(tok in command[5]
                        for tok in _FUZZ_EXCLUDED_TOKENS)):
        raise ValueError(
            f"fuzz command not allowlisted: {command!r}")
    return command


def _cargo_binary(root):
    found = shutil.which("cargo")
    if found:
        return found
    for candidate in (Path(root).parent / ".cargo" / "bin" / "cargo",
                      Path.home() / "workspace" / ".cargo" / "bin"
                      / "cargo"):
        if candidate.exists():
            return str(candidate)
    return None


def run_fuzz_plan(plan, root, limit=1, timeout=600, runner=None):
    """Execute top runnable harnesses, results linked to targets.

    Commands are deduplicated by harness (one suite may cover
    several ranked targets; every covered target is named in the
    result).  `runner(argv, cwd, timeout)` is injectable for tests;
    the default runs without a shell.  Nothing outside the
    allowlist can execute, whatever the plan contains.
    """
    if limit < 1 or timeout < 1 or timeout > 3600:
        raise ValueError("fuzz limit >= 1 and 1 <= timeout <= 3600")
    by_command = {}
    for target in plan.get("targets", []):
        harness = target.get("harness")
        if not harness:
            continue
        command = _validate_fuzz_command(list(harness["command"]))
        key = tuple(command)
        entry = by_command.setdefault(key, {
            "command": command, "harness": harness, "targets": []})
        entry["targets"].append({
            "target": target["target"],
            "priority_score": target["priority_score"],
            "proof_weakness_signals":
                target["proof_weakness_signals"],
            "impact_proof_cards": target["impact_proof_cards"],
            "linked_lean_files": target["linked_lean_files"]})
    results = []
    for entry in list(by_command.values())[:limit]:
        argv = list(entry["command"])
        started = time.monotonic()
        if runner is not None:
            outcome = runner(argv, str(root), timeout)
            status = outcome["status"]
            exit_code = outcome.get("exit_code")
            output_tail = str(outcome.get("output_tail", ""))[-4000:]
        else:
            cargo = _cargo_binary(root)
            if cargo is None:
                status, exit_code, output_tail = (
                    "unavailable", None,
                    "cargo binary not found; nothing executed")
            else:
                try:
                    proc = subprocess.run(
                        [cargo] + argv[1:], cwd=str(root),
                        capture_output=True, text=True,
                        timeout=timeout, check=False)
                    exit_code = proc.returncode
                    status = "passed" if exit_code == 0 else "failed"
                    output_tail = (proc.stdout + proc.stderr)[-4000:]
                except subprocess.TimeoutExpired as exc:
                    status, exit_code = "timeout", None
                    output_tail = str(
                        (exc.stdout or "") + (exc.stderr or ""))[-4000:]
        results.append({
            "command": argv, "harness": entry["harness"],
            "targets": entry["targets"], "status": status,
            "exit_code": exit_code,
            "duration_seconds": round(
                time.monotonic() - started, 3),
            "timeout_seconds": timeout,
            "output_tail": output_tail,
            "claimed_as_proven": False,
            "interpretation": {
                "passed": "no counterexample found in this bounded "
                          "run; not a proof",
                "failed": "counterexample or regression signal; "
                          "triage required before any claim",
                "timeout": "no verdict within the bound; not a "
                           "pass and not a counterexample",
                "unavailable": "nothing executed; no verdict",
            }.get(status, "unrecognized status; no verdict")})
    return {
        "label": "guarded fuzz/property run results linked to "
                 "atlas targets and proof-weakness signals",
        "commands_run": len(results),
        "commands_available": len(by_command),
        "limit": limit, "results": results,
        "limits": plan.get("limits", [])}


def deviation_report(nodes, edges, crate_deps, cfg=None,
                     gap_signals=None):
    """Distance from the declared architecture.

    Checks: crate layering order, dependency cycles (crate level),
    Rust files without a proof card. This is the atlas analogue of
    the engine's deviation-from-ideal: a declared spec, an exact
    list of where reality departs from it, no silent score.
    """
    cfg = cfg or {}
    declared_order = cfg.get("crate_order", CRATE_ORDER)
    order = {crate: i for i, crate in enumerate(declared_order)}
    # Dev dependencies may legitimately point "backwards" and form
    # cycles Cargo allows; layering deviation is about the shipped
    # dependency graph (normal + build), not the test graph.
    shipped = [(c, d) for c, d, *rest in crate_deps
               if not rest or rest[0] in (
                   "normal", "build", "target:normal", "target:build")]
    violations = [
        {"crate": crate, "depends_on": dep}
        for crate, dep in shipped
        if crate in order and dep in order and order[dep] >= order[crate]]
    graph = defaultdict(set)
    for crate, dep in shipped:
        graph[crate].add(dep)
        graph.setdefault(dep, set())
    certified = {e["dst"] for e in edges
                 if e["type"] == "certifies_segment"}
    uncertified = sorted(
        n["path"] for n in nodes.values()
        if n["kind"] == "file" and n["lang"] == "rust"
        and n["id"] not in certified)
    card_count = sum(1 for n in nodes.values()
                     if n["kind"] == "proof_card")
    require_cards = cfg.get("require_proof_cards")
    if require_cards is None:
        require_cards = card_count > 0
    lean_linked = {e["dst"] for e in edges
                   if e["dimension"] == "D4_proof"
                   and e["type"] in (
                       "proof_card_links", "stem_proof_link",
                       "declared_proof_link",
                       "extraction_link_inferred")}
    lean_unlinked = sorted(
        n["path"] for n in nodes.values()
        if n["kind"] == "file" and n["lang"] == "lean"
        and n["id"] not in lean_linked)
    cycles = _sccs(graph)
    # Only declared-spec departures count as deviation.  Missing
    # cards in a project that never declared them, and unlinked
    # Lean files, are coverage gaps reported beside the score.
    deviation_count = (len(violations) + len(cycles)
                       + (len(uncertified) if require_cards else 0))
    return {
        "declared_crate_order": declared_order,
        "proof_cards_required": require_cards,
        "lean_files_without_proof_link": lean_unlinked,
        "gap_signals": gap_signals or {},
        "layering_violations": violations,
        "crate_dependency_cycles": cycles,
        "rust_files_without_proof_card": uncertified,
        # Same relative-score form as the unified deviation witness:
        # scale / (scale + deviation), in (0, 1], 1 iff deviation 0.
        # The exact list above stays primary; this is only a summary.
        "deviation_count": deviation_count,
        "relative_score": round(relative_score(deviation_count), 6),
    }


def relative_score(deviation, scale=10.0):
    """scale/(scale+deviation): 1 iff deviation is 0, decreasing."""
    if deviation < 0 or scale <= 0:
        raise ValueError("deviation >= 0 and scale > 0 required")
    return scale / (scale + deviation)


def impact(data, query, depth=3, dimensions=None):
    """Reverse reachability: what depends on the matched nodes.

    D6 impact is derived, not stored. Depth counts dependency
    steps between units (files/cards/symbols), with same-unit
    expansion free: a reached file expands to the items/symbols it
    contains/defines at the same depth, and a reached symbol
    expands to its defining file at the same depth. Without that
    expansion (the pre-fix BFS) genuine transitive dependents were
    missed: reaching a dependent file never led to the symbols it
    defines, so their referencers were invisible. Restricting
    dimensions can only shrink the impact set (Lean: impact_mono).
    """
    nodes = {n["id"]: n for n in data["nodes"]}
    exact = [n["id"] for n in data["nodes"]
             if n["name"].lower() == query.lower()
             or (n["kind"] == "file"
                 and (n["path"].lower() == query.lower()
                      or n["path"].lower().endswith(
                          "/" + query.lower())))]
    # A full-path query must match that file exactly.  Without the
    # equality arm it fell through to the substring fallback, which
    # also matched every symbol node whose first-seen document was
    # that file -- i.e. the file's own dependencies -- so reverse
    # impact reported the whole codebase as dependents (measured
    # 2026-12-21: ui.rs depth1 = 52 files; true dependents are
    # main.rs + lib.rs).  Fuzz-plan ranking inherited the inflation.
    starts = exact or [n["id"] for n in data["nodes"]
                       if query.lower()
                       in (n["name"] + " " + n["path"]).lower()]
    forward_expand = defaultdict(list)   # file -> contained/defined
    defining_file = defaultdict(list)    # symbol/item -> its file
    reverse = defaultdict(list)
    for edge in data["edges"]:
        if dimensions and edge["dimension"] not in dimensions:
            continue
        reverse[edge["dst"]].append(edge["src"])
        if edge["type"] in ("contains", "defines", "certifies_segment"):
            forward_expand[edge["src"]].append(edge["dst"])
            if edge["type"] in ("contains", "defines"):
                defining_file[edge["dst"]].append(edge["src"])
    seen = {}

    def expand(unit_ids, dist):
        """Same-depth closure: file<->its items/symbols."""
        stack = list(unit_ids)
        while stack:
            node = stack.pop()
            if node in seen and seen[node] <= dist:
                continue
            seen[node] = dist
            node_kind = nodes.get(node, {}).get("kind")
            if node_kind in ("file", "proof_card"):
                # File -> contained/defined units; proof card ->
                # certified segment.  Both are same-unit expansion,
                # not a new dependency step.
                stack.extend(forward_expand[node])
            elif node_kind not in ("crate", None):
                stack.extend(defining_file[node])

    expand(starts, 0)
    frontier = list(seen)
    for dist in range(1, depth + 1):
        reached = []
        for node in frontier:
            for nxt in reverse[node]:
                if nxt not in seen:
                    reached.append(nxt)
        if not reached:
            break
        before = set(seen)
        expand(reached, dist)
        frontier = [n for n in seen if n not in before]
    return [{"depth": dist,
             **{k: nodes[i].get(k)
                for k in ("id", "kind", "name", "path", "line")}}
            for i, dist in sorted(seen.items(),
                                  key=lambda kv: (kv[1], kv[0]))
            if i in nodes]


# ------------------------------------------------- pattern machinery
# The engine's error-pattern algorithm, transferred to code: a node's
# relation fingerprint is its degree-by-dimension vector; similarity
# is Bray-Curtis (magnitude-aware — the engine's 2026-12-20 correction
# replaced magnitude-blind cosine after it reported 31.77% for two
# systems whose corrected magnitude-aware similarity is 6.42%;
# that value is the metric's output, not ground truth, and its
# held-out validity is untested). A pattern is systematic
# under the same rule as the engine: at least 3 occurrences and at
# least 34% of its cell. Similarity is observable pattern similarity,
# never proof of identical internal structure.

DIMENSION_KEYS = list(DIMENSIONS)


def pattern_vector(node):
    """Relation fingerprint: degree in each dimension, fixed order."""
    by_dim = node.get("degree_by_dimension", {})
    return [by_dim.get(dim, 0) for dim in DIMENSION_KEYS]


def directed_pattern_vector(node):
    """In/out fingerprint per dimension (12 values, fixed order).

    The undirected vector cannot distinguish a file referenced by
    many others from a file referencing many others — opposite
    coupling roles with identical fingerprints. Similarity uses
    this directed form; the undirected form stays for the
    systematic-pattern rule and old reports.
    """
    degree_in = node.get("degree_in_by_dimension", {})
    degree_out = node.get("degree_out_by_dimension", {})
    if not degree_in and not degree_out:
        # Synthetic nodes carrying only the undirected vector.
        return pattern_vector(node) + [0] * len(DIMENSION_KEYS)
    return ([degree_in.get(dim, 0) for dim in DIMENSION_KEYS]
            + [degree_out.get(dim, 0) for dim in DIMENSION_KEYS])


def bray_curtis_similarity(a, b):
    """1 - sum|a-b| / sum(a+b); 1 iff equal, 0 iff disjoint support."""
    denom = sum(a) + sum(b)
    if denom == 0:
        return 1.0
    return 1.0 - sum(abs(x - y) for x, y in zip(a, b)) / denom


def similar(data, query, top=10):
    """Files whose relation fingerprint most resembles the query file."""
    files = [n for n in data["nodes"] if n["kind"] == "file"]
    exact = [n for n in files
             if n["path"].lower().endswith("/" + query.lower())
             or n["name"].lower() == query.lower()]
    starts = exact or [n for n in files
                       if query.lower() in n["path"].lower()]
    if not starts:
        return []
    target = starts[0]
    vector = directed_pattern_vector(target)
    # Raw degrees are dominated by the semantic dimension (hundreds
    # of SCIP references vs single-digit proof links), so raw
    # similarity saturates near 1 for every large file — measured
    # 2026-12-20 on this codebase. Log1p per dimension keeps
    # magnitude information without letting one dimension erase the
    # others; both scores are reported, never merged silently.
    log_vector = [math.log1p(v) for v in vector]
    ranked = sorted(
        ({"path": n["path"], "crate": n.get("crate", ""),
          "similarity": round(bray_curtis_similarity(
              log_vector,
              [math.log1p(v) for v in directed_pattern_vector(n)]), 6),
          "raw_similarity": round(
              bray_curtis_similarity(
                  vector, directed_pattern_vector(n)), 6),
          "pattern_vector": directed_pattern_vector(n)}
         for n in files if n["id"] != target["id"]),
        key=lambda row: -row["similarity"])
    return [{"query": target["path"], "pattern_vector": vector,
             "dimensions": ([d + ":in" for d in DIMENSION_KEYS]
                            + [d + ":out" for d in DIMENSION_KEYS])}
            ] + ranked[:top]


def systematic_patterns(data, min_count=3, min_share=0.34):
    """Dominant-relation patterns per crate, engine systematic rule.

    Each Rust file's standout dimension is where its degree most
    exceeds its crate's median degree in that dimension (log ratio).
    Raw dominant degree is useless here: measured 2026-12-20, the
    semantic dimension dominates nearly every file, so every crate
    reported the same trivial pattern. A (crate, dimension) pattern
    is systematic when at least `min_count` files share that
    standout dimension and they are at least `min_share` of the
    crate's files. This probes where a crate's coupling stands out;
    it is not a quality verdict by itself.
    """
    by_crate = defaultdict(list)
    for node in data["nodes"]:
        if node["kind"] == "file" and node["lang"] == "rust":
            by_crate[node.get("crate", "")].append(node)
    patterns = []
    for crate, files in sorted(by_crate.items()):
        vectors = [pattern_vector(node) for node in files]
        medians = []
        for dim_idx in range(len(DIMENSION_KEYS)):
            values = sorted(v[dim_idx] for v in vectors)
            mid = len(values) // 2
            medians.append(values[mid] if len(values) % 2
                           else (values[mid - 1] + values[mid]) / 2
                           if values else 0)
        dominant = Counter()
        for vector in vectors:
            if any(vector):
                # Standout ratio plus a small absolute-magnitude
                # term, so a dimension that is uniformly dominant
                # in a crate (ratio 0 everywhere) still registers
                # instead of tying with trivial dimensions.
                ratios = [math.log1p(v) - math.log1p(medians[i])
                          + 0.1 * math.log1p(v)
                          for i, v in enumerate(vector)]
                dominant[DIMENSION_KEYS[ratios.index(max(ratios))]] += 1
        for dim, count in dominant.most_common():
            share = count / len(files) if files else 0.0
            if count >= min_count and share >= min_share:
                patterns.append({
                    "crate": crate, "dominant_dimension": dim,
                    "files": count, "crate_files": len(files),
                    "share": round(share, 6), "systematic": True})
    return sorted(patterns, key=lambda p: -p["share"])


def fast_search(root, query, config=None):
    """Exact line search without building the graph.

    Measured 2026-12-20: routing a plain text lookup through the
    full graph build took seconds while text search takes ~0.02s.
    Search therefore scans the same files build() indexes and
    computes the stable line ID only for matches. Same IDs, same
    matches, no graph, no cache, no writes.
    """
    root = Path(root)
    cfg = load_config(root, config)
    files = (_glob_files(root, cfg["rust"], cfg)
             + _glob_files(root, cfg["lean"], cfg))
    needle = query.lower().encode()
    matches = []
    for path in files:
        rel = str(path.relative_to(root))
        raw = path.read_bytes()
        lowered = raw.lower()
        if needle not in lowered:
            continue  # most files: one C-speed scan, no line work
        for i, (line_b, low_b) in enumerate(
                zip(raw.splitlines(), lowered.splitlines()), 1):
            if needle in low_b:
                line = line_b.decode(errors="replace")
                matches.append({
                    "id": nid("line", f"{rel}:{i}:{line}"),
                    "path": rel, "line": i,
                    "hash": hashlib.sha256(
                        line.encode()).hexdigest()[:16],
                    "text": line[:240]})
    return matches


def definition_search(root, query, config=None):
    """Declaration lines for an exact item/theorem name.

    Plain substring search returns calls and mentions as well as
    definitions (measured: 7 rows for 3 `verdict` definitions).
    This scan returns only anchored declaration lines whose declared
    name equals the query, excluding line/block comments.  It is
    syntax-level, not compiler truth: macro-generated declarations
    are not modelled.
    """
    root = Path(root)
    cfg = load_config(root, config)
    matches = []
    groups = [("rust", _glob_files(root, cfg["rust"], cfg)),
              ("lean", _glob_files(root, cfg["lean"], cfg))]
    for lang, files in groups:
        pattern = ITEM if lang == "rust" else THEOREM
        for path in files:
            rel = str(path.relative_to(root))
            raw = path.read_bytes()
            if query.encode() not in raw:
                continue
            original_lines = raw.decode(errors="replace").splitlines()
            block_depth = 0
            for i, original in enumerate(original_lines, 1):
                match = pattern.match(original)
                if (match and match.group(2) == query
                        and block_depth == 0
                        and not original.lstrip().startswith("//")):
                    matches.append({
                        "id": nid("line", f"{rel}:{i}:{original}"),
                        "path": rel, "line": i,
                        "kind": match.group(1), "name": query,
                        "hash": hashlib.sha256(
                            original.encode()).hexdigest()[:16],
                        "text": original[:240]})
                if lang == "rust":
                    # Track block comments for later candidate lines.
                    # Strings containing comment markers can disturb
                    # this syntax-level scan; SCIP remains the
                    # compiler-accurate source.
                    block_depth += original.count("/*")
                    block_depth -= original.count("*/")
                    block_depth = max(0, block_depth)
    return matches


def svg(data, mode):
    """2D / 3D-projection / impact-risk views of file nodes.

    Projections of the multidimensional graph; they lose information
    by construction and are for exploration only.
    """
    points = [n for n in data["nodes"] if n["kind"] == "file"]
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1200" '
           'height="800" style="background:#0b1020">',
           f'<text x="20" y="30" fill="white" font-size="22">'
           f'Mizan Code Atlas — {mode} projection</text>']
    pos = {}
    for node in points:
        feats = node["features"]
        if mode == "2d":
            x = 60 + node["xy"][0] * 10.8
            y = 60 + node["xy"][1] * 6.8
        elif mode == "3d":
            x = 80 + node["crate_index"] * 105 + node["xy"][0] * 4
            y = 650 - feats["size_log_lines"] * 95 - feats["layer"] * 160
        else:  # impact-risk
            x = 80 + min(feats["impact_degree"], 140) * 7
            y = 650 - min(feats["risk_proxy"], 11) * 55
        pos[node["id"]] = (x, y)
    for edge in data["edges"]:
        if edge["src"] in pos and edge["dst"] in pos:
            x1, y1 = pos[edge["src"]]
            x2, y2 = pos[edge["dst"]]
            out.append(
                f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" '
                f'y2="{y2:.1f}" stroke="#446" stroke-opacity=".35"/>')
    for node in points:
        x, y = pos[node["id"]]
        radius = max(3, min(16, math.sqrt(node["lines"]) / 2))
        color = "#6cf" if node["lang"] == "rust" else "#fc6"
        out.append(
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{radius:.1f}" '
            f'fill="{color}" fill-opacity=".8"><title>{node["path"]} '
            f'lines={node["lines"]} degree={node["degree"]}</title>'
            f'</circle>')
    out.append("</svg>")
    return "\n".join(out)


def summary(data):
    """Small committed summary: stats, deviation, top candidates."""
    stats = dict(data["stats"])
    # Committed summaries must not embed a machine-local absolute
    # config path; the config identity is its file name here.
    if stats.get("config_source"):
        stats["config_source"] = Path(
            stats["config_source"]).name
    return {
        "stats": stats,
        "dimensions": data["dimensions"],
        "deviation": data["deviation"],
        "security_audit": data.get("security_audit", {}),
        "suggestions_unproven": data.get(
            "suggestions_unproven", [])[:20],
        "fuzz_plan": {
            **{k: v for k, v in data.get("fuzz_plan", {}).items()
               if k != "targets"},
            "targets": data.get("fuzz_plan", {}).get(
                "targets", [])[:20]},
        "top_compression_candidates": [
            {k: c[k] for k in ("count", "window_lines", "example",
                               "examples", "saved_lines")}
            for c in data["compression_candidates"][:20]],
        "compression_candidate_saved_lines_top50": sum(
            c["saved_lines"] for c in data["compression_candidates"]),
    }


def _fingerprint(root, scip_path, config=None):
    """Content hash of every input build() reads, plus this tool.

    Size+mtime is not identity: a same-size edit with a restored
    mtime would reuse a stale graph.  Content hashing removes that
    assumption (hash collision remains the explicit premise, as
    with every hash ID here).  Including the atlas source and schema
    version means an algorithm fix invalidates old caches instead
    of silently serving the pre-fix graph.
    """
    root = Path(root)
    cfg = load_config(root, config)
    h = hashlib.sha256()
    h.update(f"schema:{ATLAS_SCHEMA_VERSION}\n".encode())
    h.update(Path(__file__).read_bytes())
    h.update(json.dumps(
        {k: v for k, v in cfg.items() if not k.startswith("_")},
        sort_keys=True).encode())
    patterns = (cfg["rust"] + cfg["lean"] + cfg["proof_cards"]
                + ["**/Cargo.toml", "code-atlas.toml",
                   "**/Charon.toml", "**/charon.toml",
                   "**/hax.toml", "**/.hax.toml"])
    if cfg.get("audit_baseline"):
        patterns.append(cfg["audit_baseline"])
    seen = set()
    for path in _glob_files(root, patterns, cfg):
        rel = str(path.relative_to(root))
        if rel in seen:
            continue
        seen.add(rel)
        h.update(rel.encode())
        h.update(b"\0")
        h.update(path.read_bytes())
        h.update(b"\0")
    if scip_path:
        h.update(b"scip\0")
        h.update(Path(scip_path).read_bytes())
    return h.hexdigest()


def build_cached(root, scip_path, out, need_lines=False,
                 config=None):
    """build() with a regenerable JSON cache in the output dir.

    Measured 2026-12-20: a cold impact query rebuilt the whole graph
    (~8.4s), slower than plain text search for simple lookups. The
    cache makes repeat queries load the graph instead; correctness
    rests on _fingerprint, never on trusting a stale file.

    The cache is JSON, never pickle: loading a pickle can execute
    code, so a cache file must be inert data. Edges are stored as
    compact arrays and the line index (the largest part) is omitted;
    a caller that needs lines rebuilds instead of reading a partial
    cache as if it were complete.
    """
    out = Path(out)
    cache = out / "atlas-graph-cache.json"
    fingerprint = _fingerprint(root, scip_path, config)
    if cache.exists():
        try:
            saved = json.loads(cache.read_text())
            if saved.get("fingerprint") == fingerprint:
                data = saved["data"]
                data["edges"] = [
                    {"src": e[0], "dst": e[1], "dimension": e[2],
                     "type": e[3], "precision": e[4],
                     **(e[5] if len(e) > 5 else {})}
                    for e in data["edges"]]
                data.setdefault("lines", [])
                if not need_lines or data["lines"]:
                    return data
        except Exception:
            pass  # corrupt/old cache: rebuild, never guess
    data = build(Path(root), scip_path, config)
    try:
        out.mkdir(parents=True, exist_ok=True)
        stored = dict(data)
        stored["lines"] = []
        stored["edges"] = [
            [e["src"], e["dst"], e["dimension"], e["type"],
             e["precision"],
             {k: v for k, v in e.items()
              if k not in ("src", "dst", "dimension", "type",
                           "precision")}]
            for e in data["edges"]]
        cache.write_text(json.dumps(
            {"fingerprint": fingerprint, "data": stored},
            ensure_ascii=False, separators=(",", ":")))
    except OSError:
        pass
    return data


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", default=str(ROOT))
    parser.add_argument("--config",
                        help="code-atlas.toml path (default: "
                             "<root>/code-atlas.toml if present, "
                             "else layout-agnostic defaults)")
    parser.add_argument("--scip", help="path to a rust-analyzer SCIP index")
    parser.add_argument("--run-scip", action="store_true",
                        help="run rust-analyzer scip first (compiler "
                             "precision; takes about a minute here)")
    parser.add_argument("--out", default=str(OUT_DEFAULT))
    parser.add_argument("--impact", help="reverse-impact query")
    parser.add_argument("--search", help="exact line search (fast path, "
                                         "no graph build)")
    parser.add_argument("--definitions",
                        help="exact declaration search by item name "
                             "(syntax-level, no graph build)")
    parser.add_argument("--similar", help="files with the most similar "
                                          "relation fingerprint")
    parser.add_argument("--audit", action="store_true",
                        help="measured security/drift audit JSON "
                             "(textual signals, not vulnerabilities)")
    parser.add_argument("--suggestions", action="store_true",
                        help="guarded unproven suggestions JSON "
                             "(separate from edges/deviation)")
    parser.add_argument("--fuzz-plan", action="store_true",
                        help="guarded fuzz/property target plan JSON "
                             "(ranked by impact/risk/proof gaps; "
                             "executes nothing)")
    parser.add_argument("--run-fuzz", action="store_true",
                        help="explicitly execute top allowlisted "
                             "discovered cargo-test harnesses and "
                             "link results to targets/proof signals")
    parser.add_argument("--fuzz-limit", type=int, default=1,
                        help="max harness commands for --run-fuzz")
    parser.add_argument("--fuzz-timeout", type=int, default=600,
                        help="per-command timeout seconds (<=3600)")
    parser.add_argument("--baseline",
                        help="hash baseline JSON to compare against")
    parser.add_argument("--write-baseline",
                        help="explicitly write current file hashes "
                             "as an audit baseline JSON")
    parser.add_argument("--patterns", action="store_true",
                        help="systematic dominant-relation patterns "
                             "per crate (engine rule: >=3 and >=34%%)")
    parser.add_argument("--top", type=int, default=10)
    parser.add_argument("--depth", type=int, default=3)
    parser.add_argument("--dimensions",
                        help="comma-separated dimension filter for impact")
    parser.add_argument("--write", action="store_true",
                        help="also write atlas views/summary (queries "
                             "do not write by default)")
    parser.add_argument("--no-write", action="store_true")
    parser.add_argument("--no-cache", action="store_true",
                        help="rebuild the graph instead of using the "
                             "fingerprint-checked cache")
    args = parser.parse_args(argv)

    out = Path(args.out)
    # Smooth query path: a plain search never builds the graph,
    # never writes tens of MB of views, and prints only matches.
    if (args.search or args.definitions) and not (
            args.impact or args.similar or args.patterns
            or args.audit or args.suggestions or args.baseline
            or args.fuzz_plan or args.run_fuzz
            or args.write_baseline or args.write or args.run_scip):
        if args.search:
            for entry in fast_search(Path(args.root), args.search, args.config):
                print(f'{entry["path"]}:{entry["line"]} {entry["id"]} '
                      f'{entry["text"][:160]}')
        if args.definitions:
            for entry in definition_search(Path(args.root), args.definitions,
                                           args.config):
                print(f'{entry["path"]}:{entry["line"]} {entry["id"]} '
                      f'{entry["kind"]} {entry["name"]}')
        return 0
    scip_path = args.scip
    if args.run_scip:
        scip_path = str(out / "index.scip")
        run_scip(Path(args.root), Path(scip_path))
    elif not scip_path and (out / "index.scip").exists():
        scip_path = str(out / "index.scip")

    query = bool(args.impact or args.similar or args.patterns
                 or args.audit or args.suggestions or args.baseline
                 or args.fuzz_plan or args.run_fuzz
                 or args.write_baseline
                 or args.search or args.definitions)
    write = args.write or (not query and not args.no_write)
    if args.no_cache:
        data = build(Path(args.root), scip_path, args.config)
    else:
        data = build_cached(Path(args.root), scip_path, out,
                            need_lines=write, config=args.config)
    if write and not data["lines"]:
        data = build(Path(args.root), scip_path, args.config)
    if query and not args.write:
        if args.search:
            for entry in fast_search(Path(args.root), args.search, args.config):
                print(f'{entry["path"]}:{entry["line"]} {entry["id"]} '
                      f'{entry["text"][:160]}')
        if args.definitions:
            for entry in definition_search(Path(args.root), args.definitions,
                                           args.config):
                print(f'{entry["path"]}:{entry["line"]} {entry["id"]} '
                      f'{entry["kind"]} {entry["name"]}')
        if args.impact:
            dims = (args.dimensions.split(",")
                    if args.dimensions else None)
            rows = impact(data, args.impact, args.depth, dims)
            print(json.dumps(
                {"query": args.impact, "depth": args.depth,
                 "semantics": "conservative file-unit closure: a "
                              "reached file expands to its contained/"
                              "defined units at the same depth; node "
                              "count is not an exact symbol blast "
                              "radius",
                 "impact_nodes": len(rows),
                 "impact_files": sum(
                     1 for r in rows if r["kind"] == "file"),
                 "impact_proof_cards": sum(
                     1 for r in rows if r["kind"] == "proof_card"),
                 "rows": rows[:100]},
                ensure_ascii=False, indent=1))
        if args.similar:
            print(json.dumps(similar(data, args.similar, args.top),
                             ensure_ascii=False, indent=1))
        if args.patterns:
            print(json.dumps(
                {"systematic_patterns": systematic_patterns(data),
                 "deviation": data["deviation"]},
                ensure_ascii=False, indent=1))
        if args.audit or args.baseline:
            audit = data.get("security_audit", {})
            if args.baseline:
                # Recompute only the baseline section against the
                # supplied file; card drift/signals stay as built.
                nodes = {n["id"]: n for n in data["nodes"]}
                audit = build_security_audit(
                    nodes, data["edges"],
                    data["deviation"].get("gap_signals", {}),
                    [], load_audit_baseline(args.baseline))
                audit["proof_card_drift"] = data.get(
                    "security_audit", {}).get("proof_card_drift", {})
            print(json.dumps({"security_audit": audit},
                             ensure_ascii=False, indent=1))
        if args.suggestions:
            print(json.dumps(
                {"warning": "unproven suggestions only; not edges, "
                            "deviation, or proof coverage",
                 "suggestions_unproven": data.get(
                     "suggestions_unproven", [])},
                ensure_ascii=False, indent=1))
        if args.fuzz_plan or args.run_fuzz:
            plan = data.get("fuzz_plan", {})
            output = {"fuzz_plan": plan}
            if args.run_fuzz:
                output["fuzz_run"] = run_fuzz_plan(
                    plan, Path(args.root), limit=args.fuzz_limit,
                    timeout=args.fuzz_timeout)
            print(json.dumps(output, ensure_ascii=False, indent=1))
        if args.write_baseline:
            Path(args.write_baseline).write_text(json.dumps(
                audit_baseline_document(data), indent=1,
                sort_keys=True))
            print(json.dumps(
                {"baseline_written": args.write_baseline,
                 "files": len(audit_baseline_document(data)["files"])}))
        return 0
    if write:
        out.mkdir(parents=True, exist_ok=True)
        (out / "atlas.json").write_text(json.dumps(
            {k: v for k, v in data.items() if k != "lines"},
            ensure_ascii=False, indent=1))
        (out / "line-index.json").write_text(
            json.dumps(data["lines"], ensure_ascii=False))
        (out / "summary.json").write_text(json.dumps(
            summary(data), ensure_ascii=False, indent=1))
        for mode in ("2d", "3d", "impact-risk"):
            (out / f"atlas-{mode}.svg").write_text(svg(data, mode))
    print(json.dumps(data["stats"], indent=2))
    print("deviation:", json.dumps(
        {k: (len(v) if isinstance(v, list) else v)
         for k, v in data["deviation"].items()
         if k != "declared_crate_order"}, indent=2))
    print("top compression candidates:")
    for cand in data["compression_candidates"][:10]:
        print(cand["count"], cand["example"], cand["text"][:120])
    if args.search:
        query = args.search.lower()
        for entry in data["lines"]:
            if query in entry["text"].lower():
                print(f'{entry["path"]}:{entry["line"]} {entry["id"]} '
                      f'{entry["text"][:160]}')
    if args.impact:
        dims = args.dimensions.split(",") if args.dimensions else None
        for row in impact(data, args.impact, args.depth, dims)[:100]:
            print(row)
    return 0


if __name__ == "__main__":
    sys.exit(main())
