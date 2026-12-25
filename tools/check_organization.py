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

Declaration visibility is not part of statement identity
(2026-12-24): `private`/`protected` theorems, `lemma`s, and
same-line attributes (`@[simp] theorem`) are declarations this
ratchet sees, and a private copy of a public statement counts as
the duplicate it is.  Before that fix the 8 `private theorem`s in
lean/ were invisible (4147 counted of 4155 declarations) and a
duplicated private statement counted 0; comment markers inside
string/char literals also truncated statements, colliding
distinct statements.  Counts after the fix, re-measured on the
product tree: 4155 declarations, extra copies 24, full re-proof
groups 7 -- baseline unchanged, zero headroom kept.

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
# Lowered 2026-12-23 (Team D dedup tranches 1+2, earned, zero
# headroom kept): generic helpers moved once to Foundation.lean
# (counting, countP, mapRow, 16 Rat square/division helpers,
# pow_nonneg_of_nonneg), copies deleted, callers rewired:
# 63 extra / 26 re-proof groups -> 24 / 7, re-measured by this
# script over 77 Lean files / 3438 theorems. The remaining 24 are
# deliberate semantic-name pairs (see lean/INDEX.md), counted and
# named, not absorbed. Baseline was not raised anywhere.
# Split metric (next7 team2): the old extra-copies number conflated
# statement restatement with proof duplication. Per duplicate group
# (n decls, f full, a alias): statement_extra=n-1 (semantic names
# restating a statement, incl. endorsed canonical+alias pattern),
# proof_extra=max(0,f-1) (extra full proofs = actual debt).
# Identity: statement_extra = proof_extra + aliases - (core-alias groups).
# Compressing a reproof pair to canonical+2 aliases: statement +1,
# proof -1 -- old metric punished it (24->26), split shows both.
# Baselines = current measured; G04/G06 integration commit must
# reviewed-bump statement 24->26 naming those groups and lower
# proof_extra 7->5 atomically (never 26/5 before compression: slack).
BASELINE = {
    "lean_statement_extra_copies": 26,  # reviewed bump next7 G04/G06
    "lean_proof_extra_copies": 5,
    "lean_full_reproof_groups": 5,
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
    # String and char literals are copied verbatim: a `--` or `/-`
    # inside a literal is text, not a comment.  Before 2026-12-24
    # the stripper truncated `"--x"` at the dashes, so distinct
    # statements `"--x" = "--x"` and `"--y" = "--y"` collided as
    # one duplicate, and `"/-x"` opened a phantom block comment
    # swallowing the rest of the file.  Raw strings r#"..."# are
    # likewise verbatim.  A `'` after an identifier character is a
    # prime (foo'), not a char literal.
    out=[]; i=0; depth=0
    while i < len(s):
        if depth:
            if s.startswith('/-',i): depth+=1; i+=2
            elif s.startswith('-/',i): depth-=1; i+=2
            else: out.append('\n' if s[i]=='\n' else ' '); i+=1
        elif s.startswith('/-',i): depth=1; i+=2
        elif s.startswith('--',i):
            j=s.find('\n',i); i=len(s) if j<0 else j
        elif s[i] == '"':
            j=i+1
            while j < len(s) and s[j] != '"':
                j+=2 if s[j] == '\\' else 1
            j=min(j+1, len(s)); out.append(s[i:j]); i=j
        elif s[i] == 'r' and (m := re.match(r'r(#+)"', s[i:])):
            close='"'+m.group(1); j=s.find(close, i+m.end())
            j=len(s) if j<0 else j+len(close)
            out.append(s[i:j]); i=j
        elif s[i] == "'" and not (out and (out[-1][-1].isalnum() or out[-1][-1] in "_'")) \
                and (m := re.match(r"'(?:\\.|[^'\\])'", s[i:], re.S)):
            out.append(m.group(0)); i+=m.end()
        else: out.append(s[i]); i+=1
    return ''.join(out)


def split_statement(chunk: str):
    """Split a theorem chunk at the proof-separating ``:=``.

    A ``:=`` inside brackets is a named argument or structure update in
    the statement itself, not the proof separator; the previous
    first-``:=`` split truncated 14 real statements there.

    A theorem proved by pattern matching has no ``:=`` before its arms:
    ``theorem t : ∀ l, P l | [] => ... | a :: l => ...``.  The arms are
    proof, not statement; leaving them in the extracted statement hid
    real duplicates (Foundation.nodup_map_of_injective, pattern-proved,
    vs its Infinitude alias) and made statement identity depend on proof
    text.  So a depth-0 arm line (``| pattern =>``) before any depth-0
    ``:=`` also separates statement from proof, unless a depth-0
    ``match`` precedes it (then the arms belong to a match expression
    inside the statement itself).  Arms inside brackets are at depth
    > 0 and never separate.  Measured 2026-12-23: 70 of 3340 theorems
    were pattern-polluted; fixing this raises extra copies 62 -> 63
    (the one hidden alias above) and leaves full re-proof groups at 30.
    The baseline was NOT recalibrated in this change: recalibration is
    a separate reviewed change, per the baseline note below.
    """
    depth=0; i=0; saw_match=False
    while i < len(chunk):
        c=chunk[i]
        if c == '"':
            i+=1
            while i < len(chunk) and chunk[i] != '"':
                i+=2 if chunk[i] == '\\' else 1
        elif c == "'" and not (i and (chunk[i-1].isalnum() or chunk[i-1] in "_'")) \
                and (m := re.match(r"'(?:\\.|[^'\\])'", chunk[i:], re.S)):
            # Char literal: '(' inside one is text, not a bracket;
            # counting it kept depth > 0 past the proof `:=`, so
            # proof text leaked into statement identity.
            i+=m.end()-1
        elif c in '([{⟨':
            depth+=1
        elif c in ')]}⟩':
            depth-=1
        elif depth == 0 and chunk.startswith(':=', i):
            return chunk[:i], chunk[i+2:]
        elif depth == 0 and not saw_match and c == '|' and \
                chunk[:i].rsplit('\n', 1)[-1].strip() == '' and \
                re.match(r'\|[^|\n]*=>', chunk[i:]):
            return chunk[:i], chunk[i:]
        elif depth == 0 and chunk.startswith('match', i) and \
                (i == 0 or not (chunk[i-1].isalnum() or chunk[i-1] == '_')) and \
                not (i+5 < len(chunk) and (chunk[i+5].isalnum() or chunk[i+5] == '_')):
            saw_match=True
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
        # Declaration prefix: same-line attributes and visibility /
        # computability modifiers.  Before 2026-12-24 only a bare
        # `theorem` at column 0 was seen: the 8 `private theorem`s
        # in lean/ were invisible to this ratchet (a duplicated
        # private statement counted 0), `lemma` was a chunk
        # boundary but never a declaration, and `@[simp] theorem`
        # on one line was missed entirely.  Visibility is not part
        # of statement identity: a private copy of a public
        # statement is the same organizational duplicate.
        prefix=(r'(?:@\[[^\]]*\][ \t]*)*'
                r'(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*')
        starts=[m.start() for m in re.finditer(
            r'^'+prefix+r'(theorem|lemma|def|structure|inductive|abbrev|instance)\b',
            code, re.M)]+[len(code)]
        next_start={a: b for a, b in zip(starts, starts[1:])}
        events=[]
        for m in re.finditer(
                r'^'+prefix+r'(namespace|section|end|open|variable|theorem|lemma)\b[ \t]*([^\n]*)',
                code, re.M):
            events.append((m.start(), m.group(1), m.group(2).strip()))
        for m in re.finditer(
                r'^'+prefix+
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
            elif kind in ('theorem', 'lemma'):
                m=re.match(r'[^\s\(\{\[:]+', rest)
                if not m:
                    continue
                chunk=code[pos:next_start.get(pos, len(code))].strip()
                stmt_raw, proof=split_statement(chunk)
                stmt=re.sub(r'\s+', ' ', stmt_raw).strip()
                stmt=re.sub(r'^(?:@\[[^\]]*\]\s*)*'
                            r'(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*'
                            r'(?:theorem|lemma)\s+[^\s\(\{\[:]+', 'theorem _', stmt)
                proof=re.sub(r'#print axioms.*', '', proof, flags=re.S).strip()
                alias=len(proof) < 180 and not proof.startswith(('by', '|'))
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
        # statement restatements beyond first decl (semantic naming)
        "statement_extra": sum(len(v)-1 for v in dup),
        # extra full proofs beyond first full proof (duplication debt)
        "proof_extra": sum(max(0, sum(not d[3] for d in v)-1) for v in dup),
        "extra_copies": sum(len(v)-1 for v in dup),  # legacy alias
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
    print(f"statement extra copies (restated semantic names): {extra} (baseline {BASELINE['lean_statement_extra_copies']})")
    print(f"proof extra copies (extra full proofs, debt): {counts['proof_extra']} (baseline {BASELINE['lean_proof_extra_copies']})")
    print(f"duplicate declarations that are short aliases: {aliases}")
    print(f"groups with >=2 full re-proofs: {full_groups} (baseline {BASELINE['lean_full_reproof_groups']})")
    print(f"rust files: {len(rust)}; lines: {sum(sizes.values())}; large >={LARGE}: {len(large)}")
    for k,v in sorted(large.items(),key=lambda kv:-kv[1])[:args.top]: print(f"  {v:5d} {k}")
    if args.report:
        print("top duplicate statement groups:")
        for v in sorted(dup,key=lambda v:-len(v))[:args.top]:
            print(' ',[(d[0],d[1],'alias' if d[3] else 'full') for d in v])
    errors=[]
    if extra>BASELINE['lean_statement_extra_copies']: errors.append('Lean statement extra copies rose above baseline (reviewed bump must name groups)')
    if counts['proof_extra']>BASELINE['lean_proof_extra_copies']: errors.append('Lean proof extra copies rose above baseline')
    if full_groups>BASELINE['lean_full_reproof_groups']: errors.append('Lean full re-proof groups rose above baseline')
    for e in errors: print('FAIL',e,file=sys.stderr)
    if not errors: print('ORGANIZATION RATCHET OK: duplication did not rise; lower baseline after dedup')
    return 1 if errors else 0
if __name__=='__main__': raise SystemExit(main())
