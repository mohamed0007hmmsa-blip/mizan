#!/bin/sh
# Reproducible proof-corpus count for INDEX.md.
# Counts .lean files, top-level `theorem` declarations, lines,
# and `#print axioms` lines, then checks that every family file
# (all except Foundation.lean and Master.lean) appears in the
# INDEX.md tables with its exact theorem count.
# Exits nonzero on any mismatch, so INDEX.md cannot drift again.
set -eu
cd "$(dirname "$0")"
files=0; theorems=0; lines=0; prints=0; fail=0
for f in *.lean; do
  files=$((files + 1))
  n=$(grep -c '^theorem' "$f" || true)
  theorems=$((theorems + n))
  lines=$((lines + $(wc -l < "$f")))
  prints=$((prints + $(grep -c '#print axioms' "$f" || true)))
  case "$f" in
    Foundation.lean|Master.lean) ;;
    *)
      if ! grep -q "^| \`$f\` | $n |" INDEX.md; then
        echo "MISMATCH: $f has $n theorems but INDEX.md table disagrees" >&2
        fail=1
      fi
      ;;
  esac
done
echo "files: $files"
echo "theorems: $theorems"
echo "lines: $lines"
echo "print_axioms_lines: $prints"
[ "$fail" -eq 0 ] && echo "INDEX.md tables match every family file"
exit "$fail"
