#!/bin/sh
# Reproducible proof-corpus count for INDEX.md. Comments are stripped
# (nested block comments and line comments) before counting theorem
# declarations and #print axioms lines, so words inside comments
# cannot inflate the corpus. Exits nonzero on any INDEX mismatch.
set -eu
cd "$(dirname "$0")"
python3 - <<'PYEOF'
import glob, re, sys
def strip(s):
    out=[]; i=0; depth=0
    while i < len(s):
        if depth:
            if s.startswith('/-', i): depth+=1; i+=2
            elif s.startswith('-/', i): depth-=1; i+=2
            else: out.append('\n' if s[i]=='\n' else ' '); i+=1
        elif s.startswith('/-', i): depth=1; i+=2
        elif s.startswith('--', i):
            j=s.find('\n', i); i=len(s) if j<0 else j
        else: out.append(s[i]); i+=1
    return ''.join(out)
index=open('INDEX.md').read(); files=theorems=lines=prints=fail=0
for f in sorted(glob.glob('*.lean')):
    raw=open(f).read(); code=strip(raw)
    n=len(re.findall(r'^theorem\b', code, re.M))
    files+=1; theorems+=n; lines+=raw.count('\n'); prints+=len(re.findall(r'#print axioms', code))
    if f not in ('Foundation.lean','Master.lean') and f"| `{f}` | {n} |" not in index:
        print(f"MISMATCH: {f} has {n} theorems but INDEX.md table disagrees", file=sys.stderr); fail=1
print(f"files: {files}\ntheorems: {theorems}\nlines: {lines}\nprint_axioms_lines: {prints}")
if not fail: print("INDEX.md tables match every family file")
sys.exit(fail)
PYEOF
