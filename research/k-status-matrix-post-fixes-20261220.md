# K status matrix post-fixes update — 2026-12-20

**Historical record — superseded in part.** This report records the
post-fixes update as it stood then (6 killed / 4 survived-that-clause /
11 untested, K4 3/4, K6 2/4, with K4(ii) and K6b then untested).
Those counts and every "K4(ii)/K6b untested" mention below are
historical. Current status, after `k4ii-empirical-test-20261220.md`
(K4(ii) survived-that-test, weak evidence, not diversity proof) and
`k6b-empirical-test-20261220.md` (K6b split: untestable-literal /
survived-conditional / killed-under-adaptive-targeting; no e-process
exists in code): clause level 6 killed outright / 5 survived outright /
9 untested / 1 split verdict (K6b) = 21; expanded sub-verdicts
7 killed / 6 survived / 9 untested / 1 untestable = 23; K4 4/4,
K6 3/4 addressed (one of the three is the K6b split). See
`k-matrix-k4ii-k6b-update-20261220.md` and §0 of the matrix.
No killed claim was resurrected by either new result.

Local only, unuploaded. No upload, no model/provider calls, no code
edits. Owned files only: `k1-k7-status-matrix-20261220.md` and
`docs-k-status-qualifications-20261220.md` edited, plus this report.
Nothing else edited.

Source reports (every post-fix number below re-read from these three
before writing): `k6-lock-context-binding-20261220.md`,
`semantic-exact-duplication-20261220.md`,
`diversity-dual-k-namespace-fix-20261220.md`.

## Counts (historical, at that update; superseded — see banner)

- Edits: 25 total — 14 in the matrix, 11 in the docs-qualifications
  file, plus this new report (1 file created).
- Clause counts: 21 total. Before: 5 killed / 4 survived-that-clause /
  12 untested, K6 1/4 clauses tested. After: 6 killed
  (K1a, K2a, K4(i), K4(iii-a), K6d literal, K7a) / 4
  survived-that-clause (K1c, K4(iii-b), K5a, K6c) / 11 untested
  (K1b, K2b, K2c, K3a, K3b, K4(ii), K5b, K5c, K6a, K6b, K7b),
  K6 2/4 clauses tested. No K criterion fully adjudicated.
  (All of this bullet is historical, superseded — see banner.)
- Only verdict change: K6d untested → killed (literal), per the K6d
  audit as reported in `k6-lock-context-binding-20261220.md` §4
  ("The K6d-literal kill therefore stands"). K4(iii-a) stays killed,
  K4(iii-b) stays survived-that-clause. No killed claim resurrected.

## Evidence re-read from the three source reports

- K6d partial fix (`pcas_lc.rs` only): audit gap — lock bound only
  pattern description, threshold, direction, budget, declared
  discovery seeds; family composition grindable, symmetry share
  0.20–0.85 vs median 0.50 over 200 candidate locks. Bound
  `LockContext` v2: 12/12 context substitutions rejected as
  `ContextMismatch` (12/12 invisible under legacy), 2/2 version
  substitutions rejected at lock and confirm, 20/20 malformed
  contexts rejected at lock and confirm; `pcas_lc` tests 13/13
  (10 pre-existing + 3 new); `cargo test -p engine-complexity`
  223 passed, 0 failed, 0 ignored. Pre-lock grinding still not
  prevented; declared context strings not proven truthful; fingerprint
  not a cryptographic commitment; no in-repo caller migrated.
- K4(iii) partial fix (`semantic.rs` only): before, seed_start 900241
  exact-duplicate pairs 1/28680 (seeds 900279 and 900435, both «ن»
  17×17 `+`), seed_start 900001 exact 0/28680, expected ≈0.377 pairs
  per 240; near 1206/28680 = 4.2050% fresh, 1186/28680 = 4.1353%
  original. After placement fix: exact 0/28680 both samples,
  near 1187/28680 = 4.1388% fresh, 1156/28680 = 4.0307% original
  (both below 5%), expected ≈0.00651 pairs per 240, ~58× lower, not
  impossible (e.g. 1/99 for «ن» 17×17 given same content draw);
  distinct semantic prompts per (size, symbol) at 17: 19901 →
  1292454; `cargo test -p engine-text` 83 passed, 0 failed (3 new).
  Semantic ruler changed (placement part of task; before/after scores
  not comparable seed-for-seed); near-duplication barely moved
  (4.2050% → 4.1388% fresh); skeleton narrowness not addressed.
- C2 / DIVERSITY (`diversity-dual-k-namespace-fix-20261220.md`):
  dual-cycle list renamed DC-K1 … DC-K7, 7 occurrences, exactly 1
  each, criteria now lines 140–150, rename note lines 128–138,
  bare K outside the note = 0 lines, DC-K counts DC-K1 3, DC-K2 1,
  DC-K3 1, DC-K4 1, DC-K5 1, DC-K6 1, DC-K7 3, none adjudicated.
  DIVERSITY.md former line 112 sentence replaced, now lines 111–129,
  scoped (240/240 issued, 0 exact duplicates, 206 structural
  fingerprints, 45 combinations, families 6/6, rule kinds 11/11,
  0.90 ceiling; K4(i) macro AUC 0.999907, 239/240; K4(iii) then
  exact 0/28680 original, 1/28680 fresh, near 1186/28680 = 4.1353%,
  1206/28680 = 4.2050%; semantic skeleton-B distinct 26/36 original,
  21/36 fresh), local/unuploaded. Those DIVERSITY K4(iii) numbers
  predate the placement fix.

## Edits in k1-k7-status-matrix-20261220.md (14)

1. Header: post-fix update note naming the three source reports,
   local/unuploaded, no verdict beyond their support.
2. §0 counts: 5/4/12 → 6/4/11, K6d added to killed, removed from
   untested, K6 1/4 → 2/4 tested, pre-fix counts kept as history.
3. K4(iii-a) row: historical 60-pair kill kept; post-fix before/after
   exact counts (1/28680 → 0/28680 fresh, 0/28680 original),
   expected 0.377 → 0.00651 (~58×, not impossible), 19901 → 1292454
   at 17, 83 passed 0 failed; verdict killed-stays-killed, partially
   fixed; semantic ruler changed.
4. K4(iii-b) row: historical 1290/28680 = 4.4979% kept; post-fix near
   1187/28680 = 4.1388% fresh (was 1206 = 4.2050%), 1156/28680 =
   4.0307% original (was 1186 = 4.1353%); survived-that-clause kept.
5. K6d row: "not red-teamed / untested" replaced with audit gap,
   `LockContext` v2 partial fix (12/12, 2/2, 20/20, 13/13, package
   223/0/0), verdict killed (literal) stays killed, pre-lock grinding
   not prevented, no caller migrated.
6. C1: marked resolved/superseded with rerun + placement-fix counts;
   K4(iii-a) kill proven historically and stays killed; semantic
   diversity still open, ruler changed.
7. C2: marked RESOLVED; DC-K1 … DC-K7 at lines 140–150, rename note
   lines 128–138, 7 renames, bare K outside note = 0, DC-K counts,
   none adjudicated, not in the 21.
8. §3 intro: as-found K2–K6 absence scoped as history; docs
   qualifications installed pre-fix 5/4/12 wording, now behind on
   K6d/K4(iii) until owners update; DIVERSITY/dual-cycle fixed.
9. §3 locked-confirmation bullet: as-found untested scoped; post-fix
   then K6a/K6b untested (historical; K6b now split — see banner),
   K6d killed-literal partially fixed, K6c survived;
   still not validated.
10. §3 DIVERSITY bullet: former line 112 → fixed by owner, now lines
    111–129, scoped counts listed; its K4(iii) numbers predate the
    placement fix.
11. §3 dual-cycle bullet: formerly 128–138 → DC-K1 … DC-K7 lines
    140–150, rename note 128–138, C2 resolved.
12. §4 item 5 (diversity): post-fix exact 0/28680 both samples,
    ~58× reduced not impossible, near 4.1388% fresh, skeleton-B
    26/36 and 21/36, C1 resolved as measurement contradiction not
    diversity proof.
13. §4 item 7 (PCAS-LC): then K6a/K6b untested (historical; K6b now
    split — see banner), K6d killed-literal
    partially fixed (12/12, 2/2, 20/20), pre-lock grinding not
    prevented, no caller migrated.
14. §5 cheapest next test: K4(iii) rerun, placement fix and K6d
    audit/binding marked done with counts; then-remaining cheapest
    local untested were K6b then K4(ii) (historical; both since run
    — see banner); `strict_distinct`/pool expansion and
    caller migration named as owners' code changes, not done here.

## Edits in docs-k-status-qualifications-20261220.md (11)

1. Header: pre-fix 5/4/12 scoped as status when the 15 edits were
   made; post-fix 6/4/11, K6d killed-literal, K4(iii-a) stays killed
   ~58× reduced, C2 resolved by DC-K rename; installed README/
   CHANGELOG/ARCHITECTURE/ROADMAP wording now behind on K6d/K4(iii).
2. Item 2 (README module row): then-untested scoped; post-fix then
   K6a/K6b untested (historical; K6b now split — see banner),
   K6d killed-literal partially fixed, conclusion unchanged.
3. Item 3 (README distinctness): then-unverified scoped; post-fix
   rerun 0/28680 original, 1/28680 fresh, placement fix 0/28680 both,
   ~0.00651 expected, ruler changed.
4. Item 5 (README status paragraph): then 5/4/12, post-fix 6/4/11;
   K4 post-fix exact/near counts and K6d 12/12 added.
5. Item 7 (CHANGELOG bullet): then 5/4/12, post-fix 6/4/11.
6. Item 8 (CHANGELOG unified witness): still unvalidated post-fix.
7. Item 9 (CHANGELOG diversity): K4 kills stand, ~58× reduced not
   eliminated.
8. Item 11 (ARCHITECTURE pcas_lc row): bound v2 path + legacy/unbound
   noted, no caller migrated, still unvalidated.
9. Numbers-re-read paragraph: pre-fix numbers scoped; post-fix numbers
   listed from the three reports; C2 resolved, DC-K lines 140–150,
   note 128–138.
10. "Not owned (2)" section: both marked since fixed by their owner —
    DIVERSITY.md lines 111–129 scoped counts (K4(iii) numbers predate
    placement fix); dual-cycle DC-K1 … DC-K7 lines 140–150, note
    128–138, 7 renames, bare K outside note = 0, none adjudicated.
11. Limits: §5 test done, placement fix and K6d/C2 status, current
    6/4/11, installed docs wording and DIVERSITY numbers behind,
    nothing uploaded.

## Verification (grep)

Stale-phrase grep over both owned docs for: "Not red-teamed",
"current-binary status is unverified", "duplication unverified",
"until one list is renamed", "collision itself remains",
"K6a/K6b/K6d untested", "K6a/K6b/K6d are untested",
"12/21 clauses remain", "cheapest test still",
"128–138 defines", "dual-cycle-witness-20261219.md:128".
Result: 2 hits, both explicitly historical ("then K6a/K6b/K6d
untested", "then-current-binary duplication unverified", each
followed in the same item by the post-fix status). All other stale
phrases: 0 hits. Remaining 5/4/12, 12 untested, K6 1/4 and
128–138 mentions are each labeled pre-post-fix / formerly / rename
note, with the then-current 6/4/11 (historical; superseded — see
banner) and lines 140–150 stated alongside.
No tests were run by this task (docs only); test counts quoted are
from the source reports (83 passed 0 failed; 13/13; 223 passed
0 failed 0 ignored).

## Limits

- Docs-only consolidation: no code, generator, scorer or criterion
  changed here; no measurement re-run; no model/provider calls.
- K6d-literal kill stands (pre-lock grinding not prevented);
  K4(iii-a) kill stands (exact duplication ~58× rarer in expectation,
  not impossible; >0 rule can still fire); K4(i) kill stands;
  DC-K1 … DC-K7 remain unadjudicated.
- Historical (at that update, superseded): 11/21 clauses remained
  untested and no K was fully adjudicated. Current: 9/21 untested
  plus 1/21 split verdict (K6b); K4 4/4 adjudicated at clause level
  (diversity claim still killed), K6 3/4 addressed with K6b split.
- README/CHANGELOG/ARCHITECTURE/ROADMAP still carry the pre-post-fix
  5/4/12 wording and DIVERSITY.md still carries pre-placement-fix
  K4(iii) numbers; refreshing them is their owners' work, not done
  here (not owned).
- Semantic scores before/after the placement fix are not the same
  ruler and not comparable seed-for-seed.
- All local and unuploaded; published copy unchanged until Mohamed
  orders an upload and it is read back.
