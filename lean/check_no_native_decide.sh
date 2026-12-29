#!/bin/sh
# native_decide ratchet gate (2026-12-29). Counts native_decide
# tactic occurrences in comment-stripped code (nested block
# comments and line comments removed, same stripper as
# count.sh, so the word inside a comment or header disclaimer
# cannot inflate or hide a count) and compares EXACTLY against
# native_decide_allowlist.txt: 47 tactics in 4 files
# (MixedDirect 14, DatasetDirect 12, CrosslingualDirect 12,
# LeaderboardDirect 9). Fails nonzero on: count above the
# allowlist, count below it (stale headroom is a ratchet
# failure, not a pass), any native_decide in a file not listed,
# a listed file missing, or a malformed/duplicate allowlist
# line. A string literal containing the word would count --
# fail-closed by design; no such literal exists in the corpus.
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
allow={}; fail=0
for ln,line in enumerate(open('native_decide_allowlist.txt'),1):
    line=line.strip()
    if not line or line.startswith('#'): continue
    m=re.fullmatch(r'([A-Za-z0-9_]+\.lean)\s+(\d+)', line)
    if not m:
        print(f"FAIL allowlist line {ln} malformed: {line!r}", file=sys.stderr); fail=1; continue
    if m.group(1) in allow:
        print(f"FAIL allowlist duplicate: {m.group(1)}", file=sys.stderr); fail=1
    allow[m.group(1)]=int(m.group(2))
for sub in sorted(glob.glob('*/*.lean')):
    print(f"FAIL Lean file in subdirectory (invisible to gates): {sub}", file=sys.stderr); fail=1
files=sorted(glob.glob('*.lean')); total=0; with_nd=0
for f in files:
    n=len(re.findall(r'\bnative_decide\b', strip(open(f).read())))
    total+=n; with_nd+= 1 if n else 0
    want=allow.get(f,0)
    if n!=want:
        print(f"FAIL native_decide {f}: {n} tactic(s), allowlist {want}", file=sys.stderr); fail=1
for f in allow:
    if f not in files:
        print(f"FAIL allowlist names missing file: {f}", file=sys.stderr); fail=1
print(f"native_decide tactics: {total} in {with_nd} files (allowlist total {sum(allow.values())} in {len(allow)} files)")
if not fail: print("native_decide allowlist exact")
sys.exit(fail)
PYEOF
