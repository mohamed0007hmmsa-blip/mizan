#!/bin/sh
# Build the whole Mizan proof corpus as one linked structure.
# Foundation first (shared helpers), then every module, Master
# (imports 63 modules: Foundation plus 62 of 68 family files;
# FairnessFix + 3 *Fortify standalone in the loop), then GeneralizedProof
# (imports Master) and DefinitionsIntegrated (imports
# GeneralizedProof) last. Fails if any file fails
# to compile or any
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

compile Foundation.lean
for f in *.lean; do
  case "$f" in
    Foundation.lean|Master.lean|GeneralizedProof.lean|DefinitionsIntegrated.lean) ;;
    *) compile "$f" ;;
  esac
done
compile Master.lean
compile GeneralizedProof.lean
compile DefinitionsIntegrated.lean
WARNS=$(grep -h "warning:" "$OUT"/*.log | wc -l)
echo "warnings: $WARNS"
echo "ALL PROOFS COMPILED, ZERO sorryAx"
