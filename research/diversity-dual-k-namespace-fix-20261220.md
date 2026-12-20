# Diversity claim qualification + dual-cycle K namespace fix — 2026-12-20

Local only. No upload, no model/provider calls. Owned files edited:
`rust/crates/engine-complexity/DIVERSITY.md`,
`rust/research/dual-cycle-witness-20261219.md`, and this report.
Nothing else was edited by this task.

## 1. DIVERSITY.md claim: 1 checked, 1 edited

The overbroad sentence at former line 112, "now has measured,
enforced diversity", was replaced (now lines 111–129) with a scoped
qualification that keeps the true measured facts and states the
killed/limited broader claim:

- Kept, scoped to the stratified propagation batch measured in the
  same file: 240/240 issued, 0 exact duplicates, 206 structural
  fingerprints, 45 combinations, families 6/6, rule kinds 11/11,
  0.90 pairwise-similarity ceiling enforced.
- Added limit, syndrome K4(i): surface classification macro AUC
  0.999907, 239/240 correct — prompt surface identifies family;
  the general diversity/non-stereotypy claim is killed as worded.
- Added limit, syndrome K4(iii) current binary: exact-duplicate
  prompt pairs 0/28680 on the original 240-task sample, but
  1/28680 on the prespecified fresh-seed 240-task sample (one
  semantic pair) — exact duplication is not eliminated in general.
- Added surviving bound: near-duplicate pairs 1186/28680 =
  4.1353% (original) and 1206/28680 = 4.2050% (fresh), both below
  the 5% bound.
- Added weakest-family limit: semantic skeleton-B distinct 26/36
  (original) and 21/36 (fresh).
- Links added to `k4iii-current-binary-rerun-20261220.md` and
  `k1-k7-status-matrix-20261220.md`; both verified to exist.
- Marked local and unuploaded (2026-12-20).

Numbers re-read from source files before editing:
`k1-k7-status-matrix-20261220.md` line 66 (AUC 0.999907, 239/240)
and `k4iii-current-binary-rerun-20261220.md` lines 76, 80, 105,
117, 141–151 (0/28680, 1186/28680 = 4.1353%, 1/28680,
1206/28680 = 4.2050%). The old overclaim sentence no longer
appears in DIVERSITY.md (script check: False).

## 2. Dual-cycle K namespace: 7 label occurrences renamed

`dual-cycle-witness-20261219.md` defined a different K1–K7 list
colliding with the syndrome-witness K1–K7 list (21 clauses).
Renamed by script, only inside the Kill criteria section:
7 occurrences renamed, exactly 1 each of K1, K2, K3, K4, K5, K6, K7
→ DC-K1 … DC-K7 (now lines 140–150). A historical rename note
(lines 128–138) states: rename only, criteria and wording
unchanged, none of DC-K1 through DC-K7 adjudicated, not counted
in the syndrome-witness list's 21 clauses, local and unuploaded.

Verification (script): bare K1–K7 lines remain only at lines 129,
131, 136, all inside the rename note naming the historical
dual-cycle labels and the syndrome-witness list; bare K outside
the note = 0 lines. DC-K counts in file: DC-K1 3, DC-K2 1, DC-K3 1,
DC-K4 1, DC-K5 1, DC-K6 1, DC-K7 3 (extra DC-K1/DC-K7 are the
range mentions in the rename note).

## 3. External references found (reported, not edited)

Grep over the repo (`*.md`, `*.rs`, `*.lean`, `*.py`, excluding
`target/`) for dual-cycle K labels, the dual-cycle file name, and
the criteria phrases. Outside the owned files:

- 5 reference sites in 2 files mention the dual-cycle K namespace
  or its old line range:
  - `rust/research/k1-k7-status-matrix-20261220.md:13` (file listed
    among K-mentioning reports),
  - `rust/research/k1-k7-status-matrix-20261220.md:112–121`
    (contradiction C2, the collision itself),
  - `rust/research/k1-k7-status-matrix-20261220.md:186`
    (`dual-cycle-witness-20261219.md:128–138`, second K1–K7 list),
  - `rust/research/docs-k-status-qualifications-20261220.md:82`
    ("dual-cycle K1–K7 namespace collision"),
  - `rust/research/docs-k-status-qualifications-20261220.md:107–110`
    (`dual-cycle-witness-20261219.md:128–138`, none adjudicated).
- 1 further file mention with no K labels:
  `rust/research/loop-log.md:6928`.
- 0 external mentions of the dual-cycle criteria phrases
  themselves; 0 external DC-K mentions before this fix.

These external sites were not edited (not owned). Their historical
descriptions remain understandable, but the cited line range
128–138 is now the rename note; the renamed criteria sit at
lines 140–150. Owners of those two files may update the range and
mark C2 resolved.

## 4. Verification commands and results

- `grep -n -E '\bK[1-7]\b' rust/research/dual-cycle-witness-20261219.md`
  before edit: 7 lines (128–137), 1 occurrence each K1–K7.
- Python rename script: `renamed_in_section 7`.
- Python verification script: bare K outside rename note = [];
  both DIVERSITY.md links exist = True; all 15 checked number/
  phrase strings present in DIVERSITY.md = True; old overclaim
  present = False.
- Grep for external references as listed in §3.

## Limits

- This is a wording/namespace fix only: no generator, scorer, or
  criterion changed; no diversity measurement was re-run, and the
  K4(i) kill and K4(iii) fresh-seed exact duplicate stand as
  measured in the cited reports.
- DC-K1 through DC-K7 remain unadjudicated; renaming does not
  create verdicts.
- All changes are local and unuploaded.
