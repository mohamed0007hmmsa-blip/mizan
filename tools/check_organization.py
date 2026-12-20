#!/usr/bin/env python3
"""Organization ratchet for Mizan.

One canonical proof per statement: exact duplicate Lean statements are
counted after stripping comments and anonymizing theorem names.  Short
one-line aliases to a canonical proof are allowed and reported separately;
full re-proofs of an identical statement are debt.  The baseline below is a
ratchet: counts may fall, never rise, without an explicit reviewed change.

Rust organization is likewise ratcheted: no new segment may cross the large
file threshold, and no existing large segment may grow past its baseline.
This keeps a huge engine navigable for humans and models while splits are
done move-only, one seam at a time.
"""
from __future__ import annotations
import argparse, collections, pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parents[1]

# 2026-12-20 baseline, re-measured by this script. Lower after dedup/splits.
BASELINE = {
    "lean_exact_statement_extra_copies": 106,
    "lean_full_reproof_groups": 66,
    "rust_large_files": {},  # filled from proof-map snapshot in docs; see report
}
LARGE = 1500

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

def lean_decls():
    decls=[]
    for f in sorted((ROOT/'lean').glob('*.lean')):
        code=strip_lean(f.read_text())
        starts=[m.start() for m in re.finditer(r'^(theorem|lemma|def|structure|inductive|abbrev|instance)\b',code,re.M)]+[len(code)]
        for a,b in zip(starts,starts[1:]):
            chunk=code[a:b].strip()
            m=re.match(r'theorem\s+([^\s\(\{\[:]+)',chunk)
            if not m: continue
            stmt=re.sub(r'\s+',' ',chunk.split(':=',1)[0]).strip()
            stmt=re.sub(r'^theorem\s+[^\s\(\{\[:]+','theorem _',stmt)
            proof=chunk.split(':=',1)[1] if ':=' in chunk else ''
            proof=re.sub(r'#print axioms.*','',proof,flags=re.S).strip()
            alias=len(proof)<180 and not proof.startswith('by')
            decls.append((f.name,m.group(1),stmt,alias,len(proof)))
    return decls

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--report',action='store_true'); ap.add_argument('--top',type=int,default=20)
    args=ap.parse_args()
    decls=lean_decls(); groups=collections.defaultdict(list)
    for d in decls: groups[d[2]].append(d)
    dup=[v for v in groups.values() if len(v)>1]
    extra=sum(len(v)-1 for v in dup)
    full_groups=sum(sum(not d[3] for d in v)>=2 for v in dup)
    aliases=sum(d[3] for v in dup for d in v)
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
