#!/bin/sh
# Build the whole Mizan proof corpus as one linked structure.
# Compile order is topological over local `import` lines
# (alphabetical tie-break), so a clean OUT directory works:
# alphabetical order compiled importers (e.g. AdaptiveDirect)
# before their imports (HelpersDirect) and only passed on a
# warm .olean-out, checking against potentially stale oleans.
# A local import cycle or a missing local module fails loudly.
# Fails if any file fails to compile or any
# #print axioms output mentions sorryAx.
set -eu
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
# Pinned toolchain (lean-toolchain): fail loudly on mismatch so a
# stranger reproduces the exact proof check, unless overridden.
PIN=$(sed 's/.*:v//' lean-toolchain 2>/dev/null || echo "")
VER=$("$LEAN" --version | sed -E 's/.*version ([0-9.]+).*/\1/')
if [ -n "$PIN" ] && [ "$VER" != "$PIN" ] && [ -z "${ALLOW_LEAN_VERSION_MISMATCH:-}" ]; then
  echo "FAIL lean version $VER != pinned $PIN (set ALLOW_LEAN_VERSION_MISMATCH=1 to override)" >&2
  exit 1
fi
echo "lean $VER (pinned $PIN)"
# INDEX counts must match the corpus before compiling, so CI
# (which runs this script) cannot pass on stale proof counts.
# Via sh, not ./count.sh: files uploaded through the GitHub API can
# lose the executable bit, which made CI fail with exit 126.
sh ./count.sh
# native_decide ratchet: exact allowlist (47 tactics / 4 files),
# fails on any extra, missing, or outside-file use.
sh ./check_no_native_decide.sh
OUT="${OUT:-.olean-out}"
mkdir -p "$OUT"
export LEAN_PATH="$OUT"

compile() {
  f="$1"
  m=$(basename "$f" .lean)
  if ! "$LEAN" -R . -o "$OUT/$m.olean" "$f" > "$OUT/$m.log" 2>&1; then
    echo "FAIL compile: $f" >&2
    cat "$OUT/$m.log" >&2
    exit 1
  fi
  if grep -q sorryAx "$OUT/$m.log"; then
    echo "FAIL sorryAx: $f" >&2
    grep sorryAx "$OUT/$m.log" >&2
    exit 1
  fi
  echo "ok $m"
}

# Topological order: parse `import X` lines, keep only local
# modules (X.lean in this directory), Kahn's algorithm with
# alphabetical tie-break for determinism.
ORDER=$(python3 - <<'PYEOF'
import glob, re, sys
files = sorted(glob.glob("*.lean"))
mods = {f[:-5] for f in files}
deps = {}
for f in files:
    ds = set()
    for line in open(f):
        m = re.match(r"import\s+([A-Za-z0-9_'.]+)", line)
        if m:
            top = m.group(1).split(".")[0]
            if top == f[:-5]:
                print(f"FAIL self-import: {f}", file=sys.stderr); sys.exit(1)
            if top in mods:
                ds.add(top)
            elif top not in ("Init", "Lean"):
                # Missing local module (or an undeclared external
                # dependency: this corpus is core-only, no
                # Mathlib/Std) must fail here, loudly, not as a
                # confusing compile error or a stale-olean pass.
                print(f"FAIL missing import {m.group(1)} in {f}: "
                      "not a local module and not Lean core (Init/Lean)",
                      file=sys.stderr); sys.exit(1)
    deps[f[:-5]] = ds
done, order = set(), []
while len(order) < len(files):
    ready = sorted(m for m, d in deps.items()
                   if m not in done and d <= done)
    if not ready:
        stuck = sorted(m for m in deps if m not in done)
        print("FAIL import cycle among: " + " ".join(stuck),
              file=sys.stderr)
        sys.exit(1)
    order.extend(ready)
    done.update(ready)
print("\n".join(m + ".lean" for m in order))
PYEOF
)
for f in $ORDER; do
  compile "$f"
done
WARNS=$(grep -h "warning:" "$OUT"/*.log | wc -l)
echo "warnings: $WARNS"
echo "ALL PROOFS COMPILED, ZERO sorryAx"
