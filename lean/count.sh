#!/bin/sh
# Reproducible proof-corpus count for INDEX.md. Comments are stripped
# (nested block comments and line comments) before counting theorem
# declarations and #print axioms lines, so words inside comments
# cannot inflate the corpus. Exits nonzero on any INDEX mismatch,
# on an orphan INDEX row (row naming a file that does not exist),
# and on a duplicate INDEX row for the same file.
set -eu
cd "$(dirname "$0")"
python3 - <<'PYEOF'
import glob, re, sys
def strip(s):
    out=[]; i=0; depth=0; in_str=False
    while i < len(s):
        c=s[i]
        if in_str:
            out.append('\n' if c=='\n' else ' ')
            if c=='\\' and i+1<len(s):
                out.append(' '); i+=2; continue
            if c=='"': in_str=False
            i+=1; continue
        if depth:
            if s.startswith('/-', i): depth+=1; i+=2
            elif s.startswith('-/', i): depth-=1; i+=2
            else: out.append('\n' if c=='\n' else ' '); i+=1
        elif s.startswith('/-', i): depth=1; i+=2
        elif s.startswith('--', i):
            j=s.find('\n', i); i=len(s) if j<0 else j
        elif c=='"':
            in_str=True; out.append(' '); i+=1
        else: out.append(c); i+=1
    return ''.join(out)
index=open('INDEX.md').read(); files=theorems=lines=prints=fail=0
for sub in sorted(glob.glob('*/*.lean')):
    print(f"FAIL Lean file in subdirectory (invisible to gates): {sub}", file=sys.stderr); fail=1
for m in re.finditer(r'^\|\s*`?([A-Za-z0-9_]+\.lean)`?\s*\|', index, re.M):
    if not __import__('os').path.exists(m.group(1)):
        print(f"ORPHAN INDEX row: {m.group(1)} has no file", file=sys.stderr); fail=1
lean_files=set(glob.glob('*.lean'))
rows=re.findall(r'^\| `([^`]+\.lean)` \| (\d+) \|', index, re.M)
seen=set()
for name,_n in rows:
    if name in seen:
        print(f"DUPLICATE INDEX row: {name}", file=sys.stderr); fail=1
    seen.add(name)
    if name not in lean_files:
        print(f"ORPHAN INDEX row: {name} has no file", file=sys.stderr); fail=1
for f in sorted(glob.glob('*.lean')):
    raw=open(f).read(); code=strip(raw)
    n=len(re.findall(r'^theorem\b', code, re.M))
    files+=1; theorems+=n; lines+=raw.count('\n'); prints+=len(re.findall(r'#print axioms', code))
    if f not in ('Foundation.lean','Master.lean') and f"| `{f}` | {n} |" not in index:
        print(f"MISMATCH: {f} has {n} theorems but INDEX.md table disagrees", file=sys.stderr); fail=1
totals=f"{files} files, {theorems:,} theorems, {lines:,} lines, {prints:,} `#print axioms`"
if totals not in index:
    print(f"FAIL INDEX totals disagree: expected {totals!r}", file=sys.stderr); fail=1
print(f"files: {files}\ntheorems: {theorems}\nlines: {lines}\nprint_axioms_lines: {prints}")
if not fail: print("INDEX.md tables match every family file")
sys.exit(fail)
PYEOF
