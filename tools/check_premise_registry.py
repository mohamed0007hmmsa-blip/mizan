#!/usr/bin/env python3
"""Premise-registry gate: every sculpting leaf is bound to evidence.

Prototype for Mizan premise binding (team C, 2026-12-21).  Standalone
stdlib; designed to land as rust/tools/check_premise_registry.py beside
check_proof_map.py, and to be importable by code_atlas.py for its D4
premise layer (see INTEGRATION.md).

The registry binds each proof-condition leaf to the artifacts that
discharge it:

    leaf -> theorem (Lean file + theorem name)
         -> code    (Rust file + symbol name)
         -> test    (Rust/Python file + test name)
    status: proven | mirrored | tested | empirical | unlinked

This checker verifies *binding integrity only*: the named symbols
exist, the recorded hashes still match, and the declared status is
consistent with the links present.  It never proves a theorem, never
runs a test, and never claims the Rust code equals the Lean model --
exactly the boundary check_proof_map.py already states for segments.
A leaf whose links are fresh is "bound", not "true"; truth still
comes from the Lean build, the test suite, and re-reading.

Hash model (two levels, deliberately):
  * decl_sha256 -- hash of the declaration span (the theorem / fn /
    test body).  Drift here FAILS: the bound artifact itself changed.
  * file sha256 -- hash of the whole file, as in proof-map.json.
    Drift with an unchanged declaration is a WARNING (neighbouring
    context changed; re-read, then --write-hashes), because a
    whole-file hash on a 2,000-line segment would stale every leaf
    bound to it on any unrelated edit.  --strict-file-hash promotes
    it to a failure for gates that want proof-map-style friction.

Duplicate names (e.g. many `fn new`) are resolved by the declaration
hash: existence needs >=1 declaration with the name, freshness needs
>=1 whose span hash matches.  Zero matches = stale/missing.

Status consistency (declared status must be earned by the links):
  proven    theorem required (theorem/lemma, no sorry/admit in span);
            code/test optional but must resolve if present.
  mirrored  theorem + code + test all required (Lean model mirrors
            the Rust symbol and a named test exercises it).
  tested    code + test required; theorem must be absent (with a
            theorem present the leaf is mirrored or proven -- say so).
  empirical test required (code optional); theorem must be absent; note
            required.  Passes by default (honestly labelled, counted
            as NOT discharged); --strict fails it.
  unlinked  all links absent; note required.  FAILS by default --
            that failure is the point of the gate.
            --allow-unlinked is audit-only, like --allow-stale-hash
            in check_proof_map.py.

Discharged (for Atlas summary counts) = proven + mirrored + tested.
Empirical and unlinked are never counted as discharged.

Usage:
  check_premise_registry.py [--root DIR] [REGISTRY.json]
      [--json] [--strict] [--strict-file-hash]
      [--allow-unlinked] [--allow-stale-hash] [--write-hashes]

Paths in the registry are relative to --root (default: the registry
file's grandparent if it lives in proof-map/, else its parent; in the
product tree that is rust/, matching proof-map.json entries).
Absolute paths and ".." escapes are rejected.
Exit: 0 ok, 1 gate failure, 2 usage / unreadable registry.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import pathlib
import re
import sys
from collections import Counter

SCHEMA_VERSION = 1
STATUSES = ("proven", "mirrored", "tested", "partial", "empirical", "unlinked")
DISCHARGED = ("proven", "mirrored", "tested")
LINK_KINDS = ("theorem", "code", "test")
# A status claim stronger than these words is never allowed in a note:
# binding is not executable proof (same rule as check_proof_map.py).
FORBIDDEN_CLAIMS = ("executable-proven", "binary-proven",
                    "fully-proven-rust", "proven-general-intelligence")
_HEX64 = re.compile(r"^[0-9a-f]{64}$")

_RUST_ITEM = re.compile(
    r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?"
    r"(fn|struct|enum|trait|impl|mod|const|static|type)\s+"
    r"([A-Za-z_][A-Za-z0-9_]*)")
_LEAN_DECL = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|def|structure|inductive|instance|abbrev)\s+"
    r"([A-Za-z_][A-Za-z0-9_.']*)")
_LEAN_TOP = re.compile(
    r"^(?:theorem|lemma|def|structure|inductive|instance|abbrev|"
    r"namespace|end|section|variable|open|import|axiom|@\[|/--|/-!)\b")
_LEAN_GAP = re.compile(r"(?<!\.)(?<!def )(?<!theorem )\bsorry\b"
                       r"|(?:(?m:^[ \t]*(?:[·|]\s*)?)|(?<=\bby )"
                       r"|(?<=; )|(?<=<;> ))admit\b(?!\?)")


# ---------------------------------------------------------------- text
def _blank(text, spans):
    out = list(text)
    for a, b in spans:
        for i in range(a, min(b, len(out))):
            if out[i] != "\n":
                out[i] = " "
    return "".join(out)


def _strip_rust(text):
    """Blank //, /* */, strings, raw strings, char literals."""
    spans, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            spans.append((i, j)); i = j
        elif text.startswith("/*", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/*", j):
                    depth += 1; j += 2
                elif text.startswith("*/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            spans.append((i, j)); i = j
        elif text[i] == '"' or (text[i] == "r" and i + 1 < n
                                and text[i + 1] in '"#'):
            j, hashes = i, 0
            if text[j] == "r":
                j += 1
                while j < n and text[j] == "#":
                    hashes += 1; j += 1
            if j < n and text[j] == '"':
                j += 1
                if hashes:
                    end = text.find('"' + "#" * hashes, j)
                    j = n if end < 0 else end + 1 + hashes
                else:
                    while j < n:
                        if text[j] == "\\":
                            j += 2
                        elif text[j] == '"':
                            j += 1; break
                        else:
                            j += 1
                spans.append((i, j)); i = j
            else:
                i += 1
        elif text[i] == "'" and i + 2 < n and text[i + 2] == "'":
            spans.append((i, i + 3)); i += 3
        else:
            i += 1
    return _blank(text, spans)


def _strip_lean(text):
    """Blank --, nested /- -/, and string contents."""
    spans, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            spans.append((i, j)); i = j
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth += 1; j += 2
                elif text.startswith("-/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            spans.append((i, j)); i = j
        elif text[i] == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                elif text[j] == '"':
                    j += 1; break
                elif text[j] == "\n":
                    break
                else:
                    j += 1
            spans.append((i, j)); i = j
        else:
            i += 1
    return _blank(text, spans)


def _span_hash(lines, start, end):
    """Hash original lines[start:end] (0-based, end exclusive)."""
    body = "\n".join(line.rstrip() for line in lines[start:end])
    return hashlib.sha256(body.encode()).hexdigest()


def _attr_start(lines, idx):
    """Extend a declaration start up over contiguous attribute/doc lines."""
    start = idx
    while start > 0:
        prev = lines[start - 1].strip()
        if prev.startswith(("#[", "///", "//!", "@[", "/--")):
            start -= 1
        else:
            break
    return start


# ------------------------------------------------------- declarations
def _rust_decls(text):
    """[(kind, name, start_line, end_line, is_test)] 0-based, end excl."""
    clean = _strip_rust(text)
    lines, clean_lines = text.splitlines(), clean.splitlines()
    decls = []
    for idx, line in enumerate(clean_lines):
        m = _RUST_ITEM.match(line)
        if not m:
            continue
        kind, name = m.groups()
        # Span: brace balance from the declaration line; a ';' at
        # depth 0 before any '{' ends const/static/type/mod decls.
        depth, seen_brace, end = 0, False, len(clean_lines)
        for j in range(idx, len(clean_lines)):
            for ch in clean_lines[j]:
                if ch == "{":
                    depth += 1; seen_brace = True
                elif ch == "}":
                    depth -= 1
                elif ch == ";" and depth == 0 and not seen_brace:
                    end = j + 1
                    break
            else:
                if seen_brace and depth <= 0:
                    end = j + 1
                    break
                continue
            break
        start = _attr_start(lines, idx)
        attrs = "\n".join(lines[start:idx])
        is_test = bool(re.search(r"#\[\s*(?:\w+::)*test\b", attrs))
        decls.append((kind, name, start, end, is_test))
    return decls


def _lean_decls(text):
    """[(kind, name, start_line, end_line, False)] end = next top decl."""
    clean = _strip_lean(text)
    lines, clean_lines = text.splitlines(), clean.splitlines()
    starts = []
    for idx, line in enumerate(clean_lines):
        m = _LEAN_DECL.match(line)
        if m:
            starts.append((idx, m.group(1), m.group(2)))
    decls = []
    for pos, (idx, kind, name) in enumerate(starts):
        end = len(clean_lines)
        for j in range(idx + 1, len(clean_lines)):
            if _LEAN_TOP.match(clean_lines[j]):
                end = j
                break
        decls.append((kind, name, _attr_start(lines, idx), end, False))
    return decls


def _python_decls(text):
    """Exact spans via ast: [(kind, name, start, end, is_test)]."""
    try:
        tree = ast.parse(text)
    except SyntaxError:
        return []
    decls = []
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef,
                             ast.ClassDef)):
            start = node.lineno - 1
            if node.decorator_list:
                start = min(d.lineno for d in node.decorator_list) - 1
            decls.append(("def", node.name, start, node.end_lineno,
                          node.name.startswith("test")))
    return decls


def declarations(path, text):
    if path.endswith(".rs"):
        return _rust_decls(text)
    if path.endswith(".lean"):
        return _lean_decls(text)
    if path.endswith(".py"):
        return _python_decls(text)
    return []


def _name_matches(decl_name, wanted):
    # Registry may use the namespace-qualified name (Foo.bar) while the
    # declaration line inside `namespace Foo` reads just `bar`, or the
    # reverse.  Suffix match either way; the decl hash disambiguates.
    return (decl_name == wanted or decl_name.endswith("." + wanted)
            or wanted.endswith("." + decl_name))


# ---------------------------------------------------------------- core
def _resolve_link(root, leaf_id, kind, link, errors, warnings,
                  allow_stale, strict_file_hash):
    """Verify one link. Returns 'fresh'|'stale'|'missing'|'invalid'."""
    tag = f"{leaf_id}.{kind}"
    if not isinstance(link, dict) or set(link) - {
            "file", "name", "sha256", "decl_sha256"}:
        errors.append(f"{tag}: link must be an object with only "
                      "file/name/sha256/decl_sha256")
        return "invalid"
    rel, name = link.get("file"), link.get("name")
    if not isinstance(rel, str) or not isinstance(name, str) \
            or not rel or not name:
        errors.append(f"{tag}: file and name are required strings")
        return "invalid"
    if pathlib.PurePosixPath(rel).is_absolute() or ".." in \
            pathlib.PurePosixPath(rel).parts:
        errors.append(f"{tag}: path must stay under root: {rel}")
        return "invalid"
    for key in ("sha256", "decl_sha256"):
        if not _HEX64.match(str(link.get(key, ""))):
            errors.append(f"{tag}: {key} missing/not sha256 hex "
                          "(run --write-hashes after review)")
            return "invalid"
    path = root / rel
    if not path.is_file():
        errors.append(f"{tag}: missing file {rel}")
        return "missing"
    raw = path.read_bytes()
    text = raw.decode("utf-8", errors="replace")
    lines = text.splitlines()
    wanted = name.split("::")[-1]  # allow Type::method spelling
    matches = [d for d in declarations(rel, text)
               if _name_matches(d[1], wanted)]
    if kind == "theorem":
        matches = [d for d in matches if d[0] in ("theorem", "lemma")]
        if not matches:
            errors.append(f"{tag}: no theorem/lemma {name} in {rel}")
            return "missing"
    elif kind == "test":
        if not matches:
            errors.append(f"{tag}: no test {name} in {rel}")
            return "missing"
        if not any(d[4] for d in matches):
            errors.append(f"{tag}: {name} in {rel} is not a test "
                          "(no #[test] / test_ prefix)")
            return "missing"
        matches = [d for d in matches if d[4]]
    elif not matches:
        errors.append(f"{tag}: no symbol {name} in {rel}")
        return "missing"
    if kind == "theorem":
        for _k, _n, s, e, _t in matches:
            span = _strip_lean("\n".join(lines[s:e]))
            if _LEAN_GAP.search(span):
                errors.append(f"{tag}: {name} span contains "
                              "sorry/admit; cannot bind as proven")
                return "invalid"
    decl_hashes = {_span_hash(lines, s, e) for _k, _n, s, e, _t
                   in matches}
    stale = False
    if link["decl_sha256"] not in decl_hashes:
        msg = (f"{tag}: declaration {name} in {rel} changed since "
               "binding (decl hash drift); re-read and re-bind")
        (warnings if allow_stale else errors).append(msg)
        stale = True
    if hashlib.sha256(raw).hexdigest() != link["sha256"]:
        msg = f"{tag}: file {rel} changed since binding"
        if stale:
            pass  # already failing on the declaration itself
        elif strict_file_hash and not allow_stale:
            errors.append(msg + " (strict file hash)")
            stale = True
        else:
            warnings.append(msg + "; declaration unchanged, "
                            "re-read context then --write-hashes")
    return "stale" if stale else "fresh"


_STATUS_RULES = {
    # status: (required links, forbidden links, note required)
    "proven": (("theorem",), (), False),
    "mirrored": (("theorem", "code", "test"), (), False),
    "tested": (("code", "test"), ("theorem",), False),
    "partial": (("theorem",), (), True),
    "empirical": ((), ("theorem",), True),
    # unlinked may still record a mechanism code link; theorem/test
    # evidence would reclassify it. Gate fails by default regardless.
    "unlinked": ((), ("theorem", "test"), True),
}


def check_registry(data, root, strict=False, allow_unlinked=False,
                   allow_stale=False, strict_file_hash=False):
    """Returns (errors, warnings, summary). Pure read; no writes."""
    root = pathlib.Path(root)
    errors, warnings = [], []
    if not isinstance(data, dict) \
            or data.get("schema_version") != SCHEMA_VERSION:
        return ([f"registry schema_version must be {SCHEMA_VERSION}"],
                [], premise_summary([], [], []))
    unknown = set(data) - {"schema_version", "source", "leaves"}
    if unknown:
        errors.append(f"registry unknown keys {sorted(unknown)}")
    source = data.get("source")
    if source is not None:
        # Provenance of the leaf list itself: if the sculpting
        # document the leaves were transcribed from changes, the
        # registry must be re-transcribed, not silently trusted.
        # This binds the version; it cannot prove no leaf was
        # omitted in transcription (stated limit, INTEGRATION.md).
        if not isinstance(source, dict) or set(source) - {"file", "sha256"} \
                or not _HEX64.match(str(source.get("sha256", ""))):
            errors.append("source must be {file, sha256}")
        else:
            spath = root / str(source.get("file", ""))
            if not spath.is_file():
                errors.append(f"source missing file {source.get('file')}")
            elif hashlib.sha256(spath.read_bytes()).hexdigest() \
                    != source["sha256"]:
                errors.append("source document changed since "
                              "transcription; re-derive leaf list")
    leaves = data.get("leaves")
    if not isinstance(leaves, list):
        return (["registry leaves must be a list"], [],
                premise_summary([], [], []))
    seen, results = set(), []
    for leaf in leaves:
        if not isinstance(leaf, dict):
            errors.append("leaf must be an object")
            continue
        leaf_id = leaf.get("id")
        status = leaf.get("status")
        if not isinstance(leaf_id, str) or not leaf_id:
            errors.append("leaf without string id")
            continue
        if leaf_id in seen:
            errors.append(f"{leaf_id}: duplicate leaf id")
        seen.add(leaf_id)
        unknown = set(leaf) - {"id", "statement", "status", "theorem",
                               "code", "test", "note", "branch"}
        if unknown:
            errors.append(f"{leaf_id}: unknown keys {sorted(unknown)} "
                          "(a typo here would silently unbind)")
        if not isinstance(leaf.get("statement"), str) \
                or not leaf["statement"].strip():
            errors.append(f"{leaf_id}: statement is required")
        blob = json.dumps(leaf).lower()
        for claim in FORBIDDEN_CLAIMS:
            if claim in blob:
                errors.append(f"{leaf_id}: forbidden claim {claim}")
        if status not in STATUSES:
            errors.append(f"{leaf_id}: unknown status {status!r}")
            results.append({"id": leaf_id, "status": status,
                            "links": {}})
            continue
        required, forbidden, note_needed = _STATUS_RULES[status]
        if note_needed and not str(leaf.get("note", "")).strip():
            errors.append(f"{leaf_id}: status {status} requires a "
                          "note saying why / what would discharge it")
        link_states = {}
        for kind in LINK_KINDS:
            link = leaf.get(kind)
            if kind in required and link is None:
                errors.append(f"{leaf_id}: status {status} requires "
                              f"a {kind} link")
            if kind in forbidden and link is not None:
                errors.append(f"{leaf_id}: status {status} forbids a "
                              f"{kind} link (reclassify the leaf)")
            if link is not None:
                links = link if isinstance(link, list) else [link]
                if not links:
                    errors.append(f"{leaf_id}: {kind} link list empty")
                states = [_resolve_link(
                    root, leaf_id, kind, one, errors, warnings,
                    allow_stale, strict_file_hash) for one in links]
                link_states[kind] = ("fresh" if states and all(
                    x == "fresh" for x in states) else
                    "stale" if "stale" in states else
                    states[0] if states else "invalid")
                link_states[kind + "_count"] = len(links)
        if status == "empirical" and not leaf.get("test"):
            errors.append(f"{leaf_id}: empirical requires a test "
                          "link as its evidence (code alone is not "
                          "measurement; else it is unlinked)")
        if status == "unlinked" and not allow_unlinked:
            errors.append(f"{leaf_id}: unlinked leaf (gate fails "
                          "until bound; --allow-unlinked audits only)")
        if status == "empirical" and strict:
            errors.append(f"{leaf_id}: empirical leaf under --strict")
        results.append({"id": leaf_id, "status": status,
                        "links": link_states})
    return errors, warnings, premise_summary(results, errors, warnings)


def premise_summary(results, errors, warnings):
    """Atlas-ready counts. Recomputed, never stored in the registry."""
    by_status = Counter(r["status"] for r in results)
    link_states = Counter()
    for r in results:
        for k, s in r["links"].items():
            if not k.endswith("_count"):
                link_states[s] += r["links"].get(k + "_count", 1)
    total_links = sum(v for r in results
                      for k, v in r["links"].items()
                      if k.endswith("_count"))
    return {
        "premise_leaves": len(results),
        "premise_by_status": {s: by_status.get(s, 0) for s in STATUSES},
        "premise_discharged": sum(by_status.get(s, 0)
                                  for s in DISCHARGED),
        "premise_empirical": by_status.get("empirical", 0),
        "premise_unlinked": by_status.get("unlinked", 0),
        "premise_links": total_links,
        "premise_links_fresh": link_states.get("fresh", 0),
        "premise_links_stale": link_states.get("stale", 0),
        "premise_links_missing": link_states.get("missing", 0)
        + link_states.get("invalid", 0),
        "premise_errors": len(errors),
        "premise_warnings": len(warnings),
        "premise_ok": not errors,
        "premise_unlinked_ids": sorted(
            r["id"] for r in results if r["status"] == "unlinked"),
        "premise_stale_ids": sorted(
            r["id"] for r in results
            if "stale" in r["links"].values()),
    }


def refresh_hashes(data, root):
    """Fill sha256/decl_sha256 from current files. Returns errors.

    Refuses (per link) when the file/symbol does not resolve, so
    --write-hashes can never bless a dangling binding.  With duplicate
    names it binds to the first declaration in file order; review the
    diff -- that choice is a human/model judgement, not a proof.
    """
    root = pathlib.Path(root)
    errors = []
    for leaf in data.get("leaves", []):
        for kind in LINK_KINDS:
            raw_links = leaf.get(kind)
            links = raw_links if isinstance(raw_links, list) else [raw_links]
            for link in links:
                if not isinstance(link, dict):
                    continue
                rel, name = link.get("file"), link.get("name")
                path = root / str(rel)
                if not path.is_file():
                    errors.append(f"{leaf.get('id')}.{kind}: missing {rel}")
                    continue
                raw = path.read_bytes()
                text = raw.decode("utf-8", errors="replace")
                wanted = str(name).split("::")[-1]
                matches = [d for d in declarations(str(rel), text)
                           if _name_matches(d[1], wanted)]
                if kind == "theorem":
                    matches = [d for d in matches
                               if d[0] in ("theorem", "lemma")]
                if kind == "test":
                    matches = [d for d in matches if d[4]] or matches
                if not matches:
                    errors.append(f"{leaf.get('id')}.{kind}: no {name} "
                                  f"in {rel}; hashes not written")
                    continue
                _k, _n, s0, e0, _t = matches[0]
                link["sha256"] = hashlib.sha256(raw).hexdigest()
                link["decl_sha256"] = _span_hash(text.splitlines(), s0, e0)
    return errors


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("registry", nargs="?",
                    help="premise registry JSON (default: "
                         "<root>/proof-map/premise-registry.json)")
    ap.add_argument("--root", help="paths in registry are relative "
                    "to this directory")
    ap.add_argument("--json", action="store_true",
                    help="print machine summary JSON (Atlas fields)")
    ap.add_argument("--strict", action="store_true",
                    help="also fail empirical leaves")
    ap.add_argument("--strict-file-hash", action="store_true",
                    help="file-hash drift fails even if the bound "
                         "declaration is unchanged")
    ap.add_argument("--allow-unlinked", action="store_true",
                    help="audit only: report unlinked without failing")
    ap.add_argument("--allow-stale-hash", action="store_true",
                    help="audit only: report hash drift without failing")
    ap.add_argument("--write-hashes", action="store_true",
                    help="refresh hashes after re-reading; refuses "
                         "dangling links")
    args = ap.parse_args(argv)

    if args.registry:
        registry = pathlib.Path(args.registry)
    elif args.root:
        registry = pathlib.Path(args.root) / "proof-map" \
            / "premise-registry.json"
    else:
        # Product layout: this checker lives in tools/, the registry
        # in proof-map/ beside it. (Was tools/premise-registry.json,
        # which never existed, so the no-argument invocation always
        # failed with exit 2 -- fixed 2026-12-21.)
        registry = pathlib.Path(__file__).resolve().parent.parent \
            / "proof-map" / "premise-registry.json"
    if args.root:
        root = pathlib.Path(args.root)
    elif registry.parent.name == "proof-map":
        root = registry.parent.parent
    else:
        root = registry.parent
    try:
        data = json.loads(registry.read_text())
    except (OSError, json.JSONDecodeError) as exc:
        print(f"FAIL cannot read registry {registry}: {exc}",
              file=sys.stderr)
        return 2
    if args.write_hashes:
        errs = refresh_hashes(data, root)
        if errs:
            for err in errs:
                print(f"FAIL {err}", file=sys.stderr)
            return 1
        registry.write_text(json.dumps(data, indent=1,
                                       ensure_ascii=False) + "\n")
        print(f"hashes refreshed in {registry}; re-run without "
              "--write-hashes to gate")
        return 0
    errors, warnings, summary = check_registry(
        data, root, strict=args.strict,
        allow_unlinked=args.allow_unlinked,
        allow_stale=args.allow_stale_hash,
        strict_file_hash=args.strict_file_hash)
    summary["premise_registry"] = registry.name  # basename only
    if args.json:
        print(json.dumps(summary, indent=1, sort_keys=True))
    else:
        by = summary["premise_by_status"]
        print(f"leaves: {summary['premise_leaves']} "
              f"(discharged {summary['premise_discharged']})")
        print("status: " + ", ".join(f"{k}={by[k]}" for k in STATUSES))
        print(f"links: {summary['premise_links']} "
              f"fresh={summary['premise_links_fresh']} "
              f"stale={summary['premise_links_stale']} "
              f"missing={summary['premise_links_missing']}")
    for warn in warnings:
        print(f"WARNING {warn}")
    if errors:
        for err in errors:
            print(f"FAIL {err}", file=sys.stderr)
        return 1
    if not args.json:
        print("PREMISE REGISTRY OK: every leaf bound and fresh; "
              "binding is not executable proof")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
