#!/bin/sh
# Provenance gate for research/*.json (2026-12-29). Every JSON
# results file must carry a top-level "provenance" object with
# recorded_at (non-empty string), inputs (non-empty), and commit
# (string; "unknown" is honest, absence is not), except the exact
# legacy names in provenance_legacy_allowlist.txt. A new file
# without provenance fails; a stale allowlist entry fails; a
# malformed JSON file fails. Usage: check_provenance.sh [dir]
# (dir defaults to this script's directory; the allowlist is
# always read beside this script).
set -eu
DIR="${1:-$(dirname "$0")}"
ALLOW="$(dirname "$0")/provenance_legacy_allowlist.txt"
python3 - "$DIR" "$ALLOW" <<'PYEOF'
import glob, json, os, re, sys
d, allow_path = sys.argv[1], sys.argv[2]
allow = set()
for line in open(allow_path):
    line = line.strip()
    if line and not line.startswith('#'):
        if line in allow:
            print(f"FAIL duplicate allowlist entry: {line}", file=sys.stderr); sys.exit(1)
        allow.add(line)
files = sorted(f for f in glob.glob(os.path.join(d, '**', '*'), recursive=True) if f.lower().endswith('.json') and os.path.isfile(f))
names = {os.path.relpath(f, d) for f in files}
fail = 0
for name in sorted(allow - names):
    print(f"FAIL stale legacy allowlist entry (no such file): {name}", file=sys.stderr); fail = 1
checked = exempt = 0
for f in files:
    name = os.path.relpath(f, d)
    if name in allow:
        exempt += 1; continue
    checked += 1
    try:
        data = json.load(open(f))
    except Exception as e:
        print(f"FAIL {name}: invalid JSON: {e}", file=sys.stderr); fail = 1; continue
    prov = data.get('provenance') if isinstance(data, dict) else None
    if not isinstance(prov, dict):
        print(f"FAIL {name}: no provenance object and not in legacy allowlist", file=sys.stderr); fail = 1; continue
    ra = prov.get('recorded_at')
    if not (isinstance(ra, str) and re.fullmatch(r'20\d\d-(0[1-9]|1[0-2])-(0[1-9]|[12]\d|3[01])(T.*)?', ra.strip())):
        print(f"FAIL {name}: provenance.recorded_at missing/not a real-shaped date", file=sys.stderr); fail = 1
    if not (isinstance(prov.get('inputs'), (list, dict)) and prov['inputs']):
        print(f"FAIL {name}: provenance.inputs missing/empty", file=sys.stderr); fail = 1
    if not (isinstance(prov.get('commit'), str) and prov['commit'].strip()):
        print(f"FAIL {name}: provenance.commit missing (use \"unknown\" if unknown)", file=sys.stderr); fail = 1
    if 'legacy' in prov and not isinstance(prov['legacy'], bool):
        print(f"FAIL {name}: provenance.legacy must be boolean", file=sys.stderr); fail = 1
print(f"research JSON provenance: {checked} checked, {exempt} legacy-exempt, {len(files)} total")
sys.exit(fail)
PYEOF
