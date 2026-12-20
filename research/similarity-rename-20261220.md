# Similarity rename — 2026-12-20

Scope: `lean/ErrorPatternAttack.lean` and identical copy
`rust/lean/ErrorPatternAttack.lean` only. No upload, no model/provider calls.

Change (lines 230-233 in both copies, identical):
- Doc comment now names the weighted components accurately:
  agreement, magnitude-aware Bray-Curtis, and Jaccard.
- `similarityMilli` parameter `cosine` renamed to `brayCurtis`
  (definition line 232, body line 233). Weights unchanged:
  `4 * agreement + 3 * brayCurtis + 3 * jaccard`.
- No other `cosine` occurrence existed in the file, so no theorem or
  identifier names needed renaming; no legitimate cosine-diagnostic
  definitions/theorems exist in this file. Theorem statements,
  meanings, and counts unchanged.

Verification (Lean 4.36.0, the gate version):
- `lean lean/ErrorPatternAttack.lean` exit 0.
- `lean rust/lean/ErrorPatternAttack.lean` exit 0.
- Compile outputs identical (29 `#print axioms` lines each);
  `sorryAx` count 0 in both; no `sorry` in either file.
- `sh lean/count.sh` exit 0: files 52, theorems 2637, lines 55701.
- `sh rust/lean/count.sh` exit 0: files 52, theorems 2637, lines 55701.
- Copies byte-identical (`diff` exit 0, same md5).
