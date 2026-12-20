# Docs K-status qualifications — 2026-12-20

Local only. No upload, no model/provider calls, no code edits.
Source: `research/k1-k7-status-matrix-20261220.md` §3 (docs
overstatements, file+line list) and §0–§1 verdicts as they stood
when the edits below were made: 21 clauses,
5 killed (K1a, K2a, K4(i), K4(iii-a), K7a), 4
survived-that-clause (K1c, K4(iii-b), K5a, K6c), 12 untested,
no K fully adjudicated; thresholds were illustrative defaults,
not one preregistered protocol.
Post-fix update (same day, local/unuploaded): three later reports —
`k6-lock-context-binding-20261220.md`,
`semantic-exact-duplication-20261220.md`,
`diversity-dual-k-namespace-fix-20261220.md` — supersede parts of
the status stated below. Current counts are 6 killed (K1a, K2a,
K4(i), K4(iii-a), K6d literal, K7a), 4 survived-that-clause,
11 untested; K6d is killed-literal with partial `LockContext`
binding (pre-lock grinding still not prevented), K4(iii-a) stays
killed with exact duplication ~58× reduced in expectation (not
impossible), and the dual-cycle collision (matrix C2) is resolved
by the DC-K1 … DC-K7 rename. The 15 edits below were written at
the pre-post-fix 5/4/12 status, so the README/CHANGELOG/
ARCHITECTURE/ROADMAP wording they installed is now behind the
matrix on K6d and K4(iii) until those files' owners update it;
nothing in this update edits those files. Every post-fix number
below is re-read from the three reports named above. All qualifications below are
local/unuploaded state; the published copy may not contain
them, and each edited file says so where the status is stated.
Terminology: general capabilities (قدرات عامة), hH unproven;
no superiority/first/only/contamination-proof/proves-GI claim
added anywhere. Syndrome similarity is stated as
fingerprint/index only wherever it is mentioned.

## Counts

- Claims/items checked: 22.
- Fixed or qualified in owned docs: 15 edits in 6 files
  (root `README.md` 1, `rust/README.md` 5, `rust/CHANGELOG.md`
  3, `rust/ARCHITECTURE.md` 3, `rust/ROADMAP.md` 2,
  `rust/SECURITY.md` 1; `rust/CONTRIBUTING.md` checked, no
  edit needed).
- Checked and left as correctly scoped: 5 (below).
- Checked and left because not owned by this task: 2 (below).

## Fixed (15)

1. Root `README.md` banner: local unuploaded K1–K7
   qualifications are not part of the published copy until
   uploaded and read back.
2. `rust/README.md` module row (was line 241): locked
   confirmation marked unvalidated as weakness confirmation
   (then K6a/K6b/K6d untested, only K6c survived; post-fix K6a/K6b
   still untested, K6d killed-literal partially fixed, K6c
   survived — conclusion unchanged, wording now behind).
3. `rust/README.md` distinctness paragraph: distinctness is
   not a diversity/non-stereotypy claim; K4(i) and K4(iii-a)
   kill signals, then-current-binary duplication unverified,
   K4(ii) untested. Post-fix: current-binary rerun exact 0/28680
   original, 1/28680 fresh, then placement fix exact 0/28680 both
   samples, expected ~0.00651 pairs per 240 (~58× lower, not
   impossible); K4(iii-a) stays killed, K4(ii) still untested,
   semantic ruler changed by placement.
4. `rust/README.md` deviation-profile sentence (was 651–653):
   diagnostic uses only, demoted in place (K1a killed, K7a
   killed, K7b untested).
5. `rust/README.md` new K1–K7 status paragraph after the
   K1/K7 demotion: full then-current 5/4/12 counts (post-fix
   6/4/11) and per-K consequences
   (K2a checks scorer-private/rank-limited, 135/135; K3 no
   distance=difficulty; K4 no general diversity claim,
   AUC 0.999907, 60 duplicate pairs older binary, post-fix exact
   0/28680 both samples after placement fix, ~58× reduced not
   impossible, near 1187/28680 = 4.1388% fresh; K5a
   q-count only with checks neutralised, 99/99 vs 80/81;
   K6 locked confirmation unvalidated, K6c 0/470 + 0/84, post-fix
   K6d killed-literal partially fixed by `LockContext` binding,
   12/12 context substitutions rejected, pre-lock grinding not
   prevented).
   This closes the K2–K6 absence in README.
6. `rust/README.md` observable similarity % (was 817–828):
   descriptive reporting number only, K7b held-out validity
   untested (needs ≥3 models + held-out families), syndrome
   similarity fingerprint/index only.
7. `rust/CHANGELOG.md` local-iteration bullet: full K1–K7
   then-current 5/4/12 status added (post-fix 6/4/11; closes
   K2–K6 absence in CHANGELOG),
   local/unuploaded, published copy may not contain it.
8. `rust/CHANGELOG.md` unified-witness bullet (was 37–42):
   dated qualification — locked confirmation unvalidated
   (post-fix still unvalidated: K6a/K6b untested, K6d
   killed-literal partially fixed),
   syndrome similarity fingerprint/index only.
9. `rust/CHANGELOG.md` generator-diversity bullet: dated
   qualification — not a general diversity claim (K4; post-fix
   K4(i) kill and K4(iii-a) kill both stand, exact duplication
   ~58× reduced not eliminated).
10. `rust/ARCHITECTURE.md` diversity.rs row: metrics, not a
    general diversity claim (K4).
11. `rust/ARCHITECTURE.md` pcas_lc.rs row (was 212):
    mechanism, unvalidated as weakness confirmation (K6;
    post-fix the module also has the bound `LockContext` v2 path,
    legacy path labeled legacy/unbound, no in-repo caller
    migrated — still unvalidated).
12. `rust/ARCHITECTURE.md` new K1–K7 status paragraph after
    the module table (closes K2–K6 absence in ARCHITECTURE).
13. `rust/ROADMAP.md` fresh/distinct invariant: distinctness
    is not diversity, K4 status stated (closes K absence in
    ROADMAP together with 14).
14. `rust/ROADMAP.md` honest-limits invariant: diagnostic/
    protocol demotions per K1–K7 matrix, local/unuploaded.
15. `rust/SECURITY.md` scope notes: pin+syndrome check
    exposure is measurement-integrity relevant (K2a exact
    recovery 135/135; checks scorer-private/rank-limited;
    K2b/K2c untested).

Every pre-post-fix number above was re-read against the matrix
§0–§1 as then written
(21, 5, 4, 12; 135/135; AUC 0.999907; 60 pairs; 99/99;
80/81; 0/470; 0/84) — all match. Post-fix numbers above were
re-read from the three post-fix reports (6/4/11; K6d 12/12, 2/2,
20/20, `pcas_lc` 13/13, package 223 passed 0 failed; K4(iii)
exact 1/28680 → 0/28680 fresh, 0/28680 original, near
1206/28680 = 4.2050% → 1187/28680 = 4.1388% fresh,
1186/28680 = 4.1353% → 1156/28680 = 4.0307% original, expected
~0.377 → ~0.00651 pairs per 240; DC-K rename 7 occurrences,
criteria lines 140–150, rename note lines 128–138).
K citations name the syndrome-witness list; the dual-cycle
namespace collision (matrix C2) is now resolved by the
DC-K1 … DC-K7 rename, so bare K1–K7 is the syndrome-witness
list and DC-K1 … DC-K7 is the dual-cycle list.

## Checked and left, correctly scoped (5)

- `rust/README.md` K1/K7 demotion paragraph (was 662–676):
  exact pooled counts and caveats already correct; kept,
  with the new status paragraph appended after it.
- `rust/ARCHITECTURE.md` syndrome_witness row (was 209):
  "(fingerprint/index after K1 demotion)" already correct.
- `rust/CHANGELOG.md` K1/K7 demotion (was 26–32): correct;
  extended, not rewritten.
- `rust/README.md` "general observable error-pattern law
  candidate" wording (was 837–840): "candidate" carries the
  limit; kept, now also covered by the K7b note above it.
- `rust/CONTRIBUTING.md`: no K, locked-confirmation,
  diversity, or similarity claim found by grep; no edit.

## Checked and left, not owned by this task (2) — both since fixed by their owner

- `rust/crates/engine-complexity/DIVERSITY.md` — formerly line 112,
  "now has measured, enforced diversity," overstating against
  K4(i)/K4(iii-a). **Fixed post-fix by its owner**
  (`diversity-dual-k-namespace-fix-20261220.md` §1): replaced,
  now lines 111–129, with a scoped qualification (stratified
  batch 240/240 issued, 0 exact duplicates, 206 structural
  fingerprints, 45 combinations, families 6/6, rule kinds 11/11,
  0.90 ceiling enforced; K4(i) macro AUC 0.999907, 239/240;
  K4(iii) then-current exact 0/28680 original, 1/28680 fresh,
  near 1186/28680 = 4.1353% and 1206/28680 = 4.2050%, both below
  5%; semantic skeleton-B distinct 26/36 original, 21/36 fresh),
  marked local/unuploaded. Its K4(iii) numbers predate the
  semantic placement fix (exact 0/28680 both samples after, near
  4.1388% fresh), so they are the pre-placement-fix measurement.
- `rust/research/dual-cycle-witness-20261219.md` — second,
  different list, formerly K1–K7 at lines 128–138 (matrix C2),
  none adjudicated. **Collision resolved post-fix by its owner**
  (`diversity-dual-k-namespace-fix-20261220.md` §2): 7 occurrences
  renamed DC-K1 … DC-K7, criteria now lines 140–150, historical
  rename note lines 128–138 (rename only, criteria unchanged,
  none adjudicated, not counted in the 21, local/unuploaded);
  bare K outside the note = 0 lines. Renaming creates no
  verdicts; DC-K1 … DC-K7 remain unadjudicated.

## Links/anchors

Markdown links in all touched files checked by script:
17/17 relative targets exist (rust/README.md 15,
rust/CHANGELOG.md 1, rust/ARCHITECTURE.md 1); no anchor
(`#…`) links were touched or exist in the touched files.
New code-span path `research/k1-k7-status-matrix-20261220.md`
(6 references) and existing
`research/k1-k7-dynamic-attack-20261220.md` both exist under
`rust/research/`. Post-edit grep: K2–K6 now appear in
README, CHANGELOG, ARCHITECTURE and ROADMAP (previously 0).

## Limits

Docs-only qualification: the 15 edits above changed no K
verdict. Post-fix, the matrix §5 cheapest test was done
(current-binary K4(iii) re-run: exact 0/28680 original,
1/28680 fresh) and partially fixed (placement fix: exact
0/28680 both samples, ~58× reduced in expectation, not
impossible; semantic ruler changed), K6d moved untested →
killed-literal with partial `LockContext` binding (pre-lock
grinding still not prevented), and C2 was resolved by the
DC-K1 … DC-K7 rename. Current counts: 6 killed, 4
survived-that-clause, 11/21 untested; no K fully adjudicated.
The README/CHANGELOG/ARCHITECTURE/ROADMAP wording installed by
the 15 edits still states the pre-post-fix 5/4/12 status and
needs its owners to refresh K6d/K4(iii); DIVERSITY.md's K4(iii)
numbers likewise predate the placement fix. Nothing uploaded;
the published copy still carries the unqualified wording until
Mohamed orders an upload and it is read back.
