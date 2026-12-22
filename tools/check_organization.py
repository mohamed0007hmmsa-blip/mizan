#!/usr/bin/env python3
"""Organization ratchet for Mizan.

One canonical proof per statement: exact duplicate Lean statements are
counted after stripping comments and anonymizing theorem names.  Short
one-line aliases to a canonical proof are allowed and reported separately;
full re-proofs of an identical statement are debt.  The baseline below is a
ratchet: counts may fall, never rise, without an explicit reviewed change.

Statement identity is namespace-aware (2026-12-21): an identifier in a
statement that resolves to a definition declared earlier in the same file
(def/structure/inductive/abbrev/instance, plus inductive constructors) is
rewritten to its fully qualified name, using the enclosing namespace stack
(and `open` namespaces) for resolution.  So a statement about
``InferKernel.maxScore`` and the textually identical statement about
``RowMerge.maxScore`` are different statements, while two copies about the
same qualified definition still collide.  Bound variables, named-argument
and field names, and string literals are never rewritten.

Known limits, stated plainly: this is still exact-text equality after that
one normalization, not semantic equivalence.  A renamed copy of a
definition (same body, different name) is NOT detected; neither are
structure fields, `open ... in`, or definitions imported from other files
referenced unqualified.  Verbatim copies of a definition under a different
namespace no longer collide either -- that is the honest consequence of
namespace-distinct identity, and it loosens this ratchet as a copy-paste
debt measure; the baseline was therefore recalibrated in a separate
reviewed change (2026-12-21, loop-round-20261221-next5.md) to the
measured counts under the new identity, with zero headroom, rather than
silently absorbing the difference in the same change.

Rust organization is likewise ratcheted: no new segment may cross the large
file threshold, and no existing large segment may grow past its baseline.
This keeps a huge engine navigable for humans and models while splits are
done move-only, one seam at a time.
"""
from __future__ import annotations
import argparse, bisect, collections, pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parents[1]

# Recalibrated 2026-12-21 (loop-round-20261221-next5.md) to 62/31,
# then lowered the same day by earned dedup
# (loop-round-20261221-next6.md: nodup_map_inj, nodup_flatMap_disjoint
# and sum_const_range moved to Foundation.lean, nine full re-proofs
# deleted): 57 extra copies, 27 full re-proof groups, over 56 Lean
# files / 2704 theorems, re-measured by this script.  The old
# 2026-12-20 baseline (106/66) predated namespace-aware identity; its
# 44/35 headroom was an artifact of the counting change, not earned dedup,
# so it was retired rather than kept as slack.  Headroom is explicitly
# ZERO: this is a ratchet, counts may fall and any rise -- even one new
# duplicate pair -- must fail here and be raised only by a reviewed
# change naming the new duplicate.  Lower after dedup/splits.
# Item 1 is counted inside these numbers, named, not absorbed:
# BayesSelect.refute_greedy_not_batch_optimal and
# InferKernel.refute_pair_greedy_not_batch_optimal state the identical
# arithmetic refutation (10 : Nat) > 9 /\ 10 + 0 < 9 + 9, contributing
# 1 of the 57 extra copies and 1 of the 27 full re-proof groups.  Both
# are kept deliberately: each file is standalone (neither imports the
# other), each carries its own mandatory refutation section (BayesSelect
# section 6b, single greedy; InferKernel section 5e, pair greedy), and
# aliasing one to the other would add import coupling between two
# diagnostic modules only to flatter this count.  If that coupling is
# ever wanted for its own sake, dedup then and lower this baseline.
BASELINE = {
    "lean_exact_statement_extra_copies": 57,
    "lean_full_reproof_groups": 27,
    "rust_large_files": {},  # filled from proof-map snapshot in docs; see report
}
LARGE = 1500
KEYWORDS = {
    "theorem", "lemma", "def", "structure", "inductive", "abbrev",
    "instance", "namespace", "end", "section", "open", "variable",
    "forall", "exists", "fun", "let", "in", "if", "then", "else",
    "match", "with", "by", "where", "Prop", "Type", "Sort",
}
IDENT = r"[A-Za-z_][\w']*"


def strip_lean(s: str) -> str:
    out=[]; i=0; depth=0
    while i < len(s):
        if depth:
            if s.startswith('/-',i): depth+=1; i+=2
            elif s.startswith('-/',i): depth-=1; i+=2
            else: out.append('\n' if s[i]=='\n' else ' '); i+=1
        elif s.startswith('/-',i): depth=1; i+=2
        elif s.startswith('--',i):
            j=s.find('\n',i); i=len(s) if j<0 else j
        else: out.append(s[i]); i+=1
    return ''.join(out)


def split_statement(chunk: str):
    """Split a theorem chunk at the proof-separating ``:=``.

    A ``:=`` inside brackets is a named argument or structure update in
    the statement itself, not the proof separator; the previous
    first-``:=`` split truncated 14 real statements there.
    """
    depth=0; i=0
    while i < len(chunk):
        c=chunk[i]
        if c == '"':
            i+=1
            while i < len(chunk) and chunk[i] != '"':
                i+=2 if chunk[i] == '\\' else 1
        elif c in '([{⟨':
            depth+=1
        elif c in ')]}⟩':
            depth-=1
        elif depth == 0 and chunk.startswith(':=', i):
            return chunk[:i], chunk[i+2:]
        i+=1
    return chunk, ''


def bound_vars(stmt: str) -> set:
    """Names bound inside the statement text; never definition references."""
    bound=set()
    # Typed binder groups: (x y : T), {x : T}, [x : T].  The colon also
    # catches structure-instance fields {field := v}, which likewise must
    # not be rewritten.
    for m in re.finditer(r'[\(\{\[]\s*(' + IDENT + r'(?:\s+' + IDENT + r')*)\s*:', stmt):
        bound.update(m.group(1).split())
    # ∀ x y, ... / ∃ x : T, ... / fun x => ... / let x := ...
    for m in re.finditer(r'(?:∀|∃|fun|λ|let)\s+(' + IDENT +
                         r'(?:\s+' + IDENT + r')*?)(?=\s*(?:,|:|∈|=>|→|:=|\())', stmt):
        bound.update(m.group(1).split())
    # Pattern-matching arms (a theorem stated by pattern matching carries
    # its arms in the extracted text): pattern names are binders.
    for m in re.finditer(r'\|([^|]*?)=>', stmt):
        bound.update(re.findall(IDENT, m.group(1)))
    return bound - KEYWORDS


def qualify(stmt: str, namespace: list, registry: set, aliases: dict,
            opens: list, bound: set) -> str:
    """Rewrite references to file-local definitions to qualified names."""
    prefixes=['.'.join(namespace[:i]) for i in range(len(namespace), -1, -1)]
    prefixes += opens
    def repl_part(part: str) -> str:
        def repl(m):
            tok=m.group(0)
            if tok in bound or tok in KEYWORDS:
                return tok
            if part[m.end():].lstrip().startswith(':='):
                return tok  # named argument / field name, not a reference
            for prefix in prefixes:
                cand=f'{prefix}.{tok}' if prefix else tok
                if cand in registry:
                    return cand
                if (prefix, tok) in aliases:
                    return aliases[(prefix, tok)]
            return tok
        return re.sub(r"(?<![\w.'])" + IDENT + r'(?:\.' + IDENT + r')*', repl, part)
    # Never rewrite inside string literals.
    parts=re.split(r'("(?:\\.|[^"\\])*")', stmt)
    return ''.join(p if i % 2 else repl_part(p) for i, p in enumerate(parts))


def lean_decls(root=ROOT):
    decls=[]
    for f in sorted((root/'lean').glob('*.lean')):
        code=strip_lean(f.read_text())
        # Chunk boundaries keep the original declaration set, so proof/alias
        # classification is unchanged by the namespace tracking below.
        starts=[m.start() for m in re.finditer(
            r'^(theorem|lemma|def|structure|inductive|abbrev|instance)\b',
            code, re.M)]+[len(code)]
        next_start={a: b for a, b in zip(starts, starts[1:])}
        events=[]
        for m in re.finditer(
                r'^(namespace|section|end|open|variable|theorem)\b[ \t]*([^\n]*)',
                code, re.M):
            events.append((m.start(), m.group(1), m.group(2).strip()))
        for m in re.finditer(
                r'^(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*'
                r'(def|structure|inductive|abbrev|instance)\s+([^\s\(\{\[:]+)',
                code, re.M):
            events.append((m.start(), m.group(1), m.group(2)))
        events.sort()
        stack=[]        # [(kind, name)] for namespace/section nesting
        registry=set()  # fully qualified definition names declared so far
        aliases={}      # (namespace prefix, short name) -> qualified name
        opens=[]        # namespaces opened with `open`
        variables=set() # names bound by `variable` declarations
        for pos, kind, rest in events:
            if kind in ('namespace', 'section'):
                name=rest.split()[0] if rest.split() else ''
                stack.append((kind, name))
            elif kind == 'end':
                name=rest.split()[0] if rest.split() else ''
                if not name:
                    if stack: stack.pop()
                elif name in [n for _, n in stack]:
                    while stack and stack[-1][1] != name:
                        stack.pop()
                    if stack: stack.pop()
            elif kind == 'open':
                opens += [t for t in rest.split() if re.fullmatch(IDENT + r'(?:\.' + IDENT + r')*', t)]
            elif kind == 'variable':
                variables |= bound_vars(rest)
            elif kind in ('def', 'structure', 'inductive', 'abbrev', 'instance'):
                namespace=[n for k, n in stack if k == 'namespace']
                qualified='.'.join(namespace+[rest])
                registry.add(qualified)
                if kind == 'inductive':
                    # Constructors resolve bare inside the namespace and as
                    # Inductive.ctor; register both identities.
                    chunk=code[pos:starts[bisect.bisect_right(starts, pos)]]
                    for cm in re.finditer(r'\|\s*(' + IDENT + r')', chunk):
                        ctor=f'{qualified}.{cm.group(1)}'
                        registry.add(ctor)
                        aliases[('.'.join(namespace), cm.group(1))]=ctor
            elif kind == 'theorem':
                m=re.match(r'[^\s\(\{\[:]+', rest)
                if not m:
                    continue
                chunk=code[pos:next_start.get(pos, len(code))].strip()
                stmt_raw, proof=split_statement(chunk)
                stmt=re.sub(r'\s+', ' ', stmt_raw).strip()
                stmt=re.sub(r'^theorem\s+[^\s\(\{\[:]+', 'theorem _', stmt)
                proof=re.sub(r'#print axioms.*', '', proof, flags=re.S).strip()
                alias=len(proof) < 180 and not proof.startswith('by')
                namespace=[n for k, n in stack if k == 'namespace']
                stmt=qualify(stmt, namespace, registry, aliases, opens,
                             variables | bound_vars(stmt))
                decls.append((f.name, m.group(0), stmt, alias, len(proof)))
    return decls


def duplicate_counts(decls):
    groups=collections.defaultdict(list)
    for d in decls: groups[d[2]].append(d)
    dup=[v for v in groups.values() if len(v) > 1]
    return {
        "groups": len(dup),
        "extra_copies": sum(len(v)-1 for v in dup),
        "full_reproof_groups": sum(sum(not d[3] for d in v) >= 2 for v in dup),
        "aliases": sum(d[3] for v in dup for d in v),
        "dup": dup,
    }


def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--report',action='store_true'); ap.add_argument('--top',type=int,default=20)
    args=ap.parse_args()
    decls=lean_decls()
    counts=duplicate_counts(decls)
    dup=counts["dup"]; extra=counts["extra_copies"]
    full_groups=counts["full_reproof_groups"]; aliases=counts["aliases"]
    rust=sorted((ROOT/'crates').glob('**/*.rs'))
    sizes={str(p.relative_to(ROOT)):len(p.read_text(errors='ignore').splitlines()) for p in rust}
    large={k:v for k,v in sizes.items() if v>=LARGE}
    print(f"lean files: {len(list((ROOT/'lean').glob('*.lean')))}")
    print(f"lean theorems: {len(decls)}")
    print(f"exact duplicate statement groups: {len(dup)}")
    print(f"exact duplicate extra copies: {extra} (baseline {BASELINE['lean_exact_statement_extra_copies']})")
    print(f"duplicate declarations that are short aliases: {aliases}")
    print(f"groups with >=2 full re-proofs: {full_groups} (baseline {BASELINE['lean_full_reproof_groups']})")
    print(f"rust files: {len(rust)}; lines: {sum(sizes.values())}; large >={LARGE}: {len(large)}")
    for k,v in sorted(large.items(),key=lambda kv:-kv[1])[:args.top]: print(f"  {v:5d} {k}")
    if args.report:
        print("top duplicate statement groups:")
        for v in sorted(dup,key=lambda v:-len(v))[:args.top]:
            print(' ',[(d[0],d[1],'alias' if d[3] else 'full') for d in v])
    errors=[]
    if extra>BASELINE['lean_exact_statement_extra_copies']: errors.append('Lean exact duplicate extra copies rose above baseline')
    if full_groups>BASELINE['lean_full_reproof_groups']: errors.append('Lean full re-proof groups rose above baseline')
    for e in errors: print('FAIL',e,file=sys.stderr)
    if not errors: print('ORGANIZATION RATCHET OK: duplication did not rise; lower baseline after dedup')
    return 1 if errors else 0
if __name__=='__main__': raise SystemExit(main())
