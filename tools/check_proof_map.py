#!/usr/bin/env python3
"""Proof-map gate: every Rust segment has an adjacent certificate card.

The card is an index to the canonical Lean corpus, never a copy of a proof
and never a claim that the Rust executable was extracted from Lean.  A source
hash in proof-map.json makes this gate fail after code changes until a human
or model re-reads the segment, updates its classification, and regenerates
the cards.  That deliberate friction is the filtering standard.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys
from collections import Counter

ROOT = pathlib.Path(__file__).resolve().parents[1]
MAP = ROOT / "proof-map" / "proof-map.json"
ALLOWED = {
    "direct-model",
    "partial-model",
    "bounded-formal",
    "empirical-only",
    "interface-only",
}
FORBIDDEN_CLAIMS = ("executable-proven", "binary-proven", "fully-proven-rust")


def card_text(entry: dict, levels: dict) -> str:
    lean = entry["lean"]
    if lean:
        links = "\n".join(
            f"- [`lean/{name}`](../../../../lean/{name})" for name in lean
        )
    else:
        links = "- None. This segment makes no Lean theorem claim."
    verify = "\n".join(f"  {cmd}" for cmd in entry["verify"])
    return f"""# Proof certificate card — `{entry['source']}`

> Adjacent index card, generated from `proof-map/proof-map.json`.
> Canonical proofs live once in `lean/`; do not copy theorem bodies here.

- **Segment:** `{entry['source']}` ({entry['lines']} lines, {entry.get('functions', '?')} functions, {entry.get('tests', '?')} inline tests at snapshot)
- **Crate:** `{entry['crate']}`
- **Correspondence level:** `{entry['level']}` — {levels.get(entry['level'], 'FORBIDDEN/UNKNOWN LEVEL')}
- **Source SHA-256 at classification:** `{entry['sha256']}`

## Canonical Lean file(s)

{links}

## Capability covered

{entry['capability']}.

## Explicit gap / refutation boundary

{entry['gap']}.

This card does **not** prove that the compiled Rust binary equals the Lean
model. Correspondence evidence is the named model plus executable tests,
equivalence/fuzz checks, and re-verification at admission boundaries.

## Re-verify

```sh
{verify}
```

If the source hash changes, `check_proof_map.py` fails. Re-read the segment,
reclassify it honestly, update the manifest hash/lines, then regenerate:

```sh
python3 tools/check_proof_map.py --write-cards
```
"""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-cards", action="store_true", help="regenerate adjacent cards")
    ap.add_argument("--allow-stale-hash", action="store_true", help="report stale hashes without failing (audit only)")
    args = ap.parse_args()

    data = json.loads(MAP.read_text())
    levels = data["levels"]
    entries = data["entries"]
    errors: list[str] = []
    warnings: list[str] = []

    sources = sorted(str(p.relative_to(ROOT)) for p in ROOT.glob("crates/**/*.rs"))
    mapped = [e["source"] for e in entries]
    if sorted(mapped) != sources:
        errors.append(
            f"coverage mismatch: mapped={len(mapped)} actual={len(sources)} "
            f"unmapped={sorted(set(sources)-set(mapped))} orphan={sorted(set(mapped)-set(sources))}"
        )
    if len(mapped) != len(set(mapped)):
        errors.append("duplicate source entries")
    cards = [e["card"] for e in entries]
    if len(cards) != len(set(cards)):
        errors.append("duplicate card paths")

    for e in entries:
        if e["level"] not in ALLOWED:
            errors.append(f"{e['source']}: forbidden/unknown level {e['level']}")
        blob = json.dumps(e).lower()
        for claim in FORBIDDEN_CLAIMS:
            if claim in blob:
                errors.append(f"{e['source']}: forbidden claim {claim}")
        src = ROOT / e["source"]
        if src.exists():
            raw = src.read_bytes()
            digest = hashlib.sha256(raw).hexdigest()
            if digest != e["sha256"]:
                msg = f"{e['source']}: source changed since classification"
                (warnings if args.allow_stale_hash else errors).append(msg)
            # Counts are claims too: a matching hash once let a wrong
            # function count through (infer_kernel 38 vs 56, found
            # 2026-12-21). Recompute with the audit_claims.py fn
            # definition so card numbers cannot drift from source.
            text = raw.decode("utf-8")
            actual = {
                "lines": len(text.splitlines()),
                "functions": len(re.findall(
                    r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?"
                    r"(?:unsafe\s+)?fn\s+\w+", text, re.M)),
                "tests": text.count("#[test]"),
            }
            for key, value in actual.items():
                if e.get(key) != value:
                    errors.append(
                        f"{e['source']}: card {key}={e.get(key)} "
                        f"but source has {value}")
        for name in e["lean"]:
            if not (ROOT / "lean" / name).exists():
                errors.append(f"{e['source']}: missing lean/{name}")
        if e["level"] in {"direct-model", "partial-model", "bounded-formal"} and not e["lean"]:
            errors.append(f"{e['source']}: model level without Lean file")
        card = ROOT / e["card"]
        expected = card_text(e, levels)
        if args.write_cards:
            card.parent.mkdir(parents=True, exist_ok=True)
            card.write_text(expected)
        elif not card.exists():
            errors.append(f"missing card {e['card']}")
        elif card.read_text() != expected:
            errors.append(f"stale card {e['card']} (run --write-cards after review)")
        if card.exists():
            for link in re.findall(r"\]\(([^)]+)\)", card.read_text()):
                if not (card.parent / link).resolve().exists():
                    errors.append(f"{e['card']}: broken link {link}")

    for name in data.get("theory_lean_files", []):
        if not (ROOT / "lean" / name).exists():
            errors.append(f"theory layer: missing lean/{name}")

    actual_cards = sorted(
        str(p.relative_to(ROOT)) for p in ROOT.glob("crates/*/proof/**/*.md")
    )
    if not args.write_cards and actual_cards != sorted(cards):
        errors.append(
            f"card coverage mismatch: actual={len(actual_cards)} mapped={len(cards)} "
            f"orphan={sorted(set(actual_cards)-set(cards))}"
        )

    counts = Counter(e["level"] for e in entries)
    large = [(e["lines"], e["source"]) for e in entries if e["lines"] >= 1500]
    print(f"segments: {len(entries)}")
    print("levels: " + ", ".join(f"{k}={counts[k]}" for k in sorted(counts)))
    print(f"rust lines mapped: {sum(e['lines'] for e in entries)}")
    print(f"functions mapped: {sum(e.get('functions', 0) for e in entries)}; inline tests: {sum(e.get('tests', 0) for e in entries)}")
    print(f"large segments >=1500 lines (split candidates): {len(large)}")
    for lines, source in sorted(large, reverse=True):
        print(f"  {lines:5d} {source}")
    for w in warnings:
        print(f"WARNING {w}")
    if errors:
        for err in errors:
            print(f"FAIL {err}", file=sys.stderr)
        return 1
    print("PROOF MAP OK: every Rust segment has one adjacent card; no executable-proof claim")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
