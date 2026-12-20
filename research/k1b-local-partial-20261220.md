# K1b partial local test — cause-label accuracy on existing wrong replies

Date: 2026-12-20. Local only: no model/provider calls, no upload, no edits
to existing files. Script: `runs/k1b_local_partial_20261220.py` (prints JSON
to stdout, writes nothing; rerun output byte-identical).
Clause: `k1-k7-status-matrix-20261220.md` K1b — kill if syndrome decode does
not beat the violated-constraint list on cause-label accuracy / next-task
prediction by ≥5 pp / AUC +0.03.

## Verdict up front

**K1b still cannot be adjudicated. Neither killed nor survived.**
Under the strict decode-only operationalisation below, syndrome cause
diagnosis is far worse than the violated-constraint list (7/20 vs 20/20,
−65 pp) — but that number mostly restates K1a (13/20 replies are beyond
radius, so the decoder abstains), the cause labels collapse to one class
(19/20 position drift), and under the equally legitimate fallback reading
of the same unspecified clause the result flips to a 20/20 vs 20/20 tie.
A clause whose verdict flips on an unspecified abstention rule, measured
on a one-class label set, has not been tested. What this partial test does
establish: there is no local evidence that syndrome decode beats the
violated-constraint list on cause labels, and the burden of proof stays on
the syndrome. The next-task AUC half of K1b remains entirely untested
(no next-task outcomes exist).

## Prespecification (before running the script; not blind)

Full text in the script header. Honesty note: the aggregate error structure
was already published in `k1-k7-dynamic-attack-20261220.md`, so this is a
prespecified operationalisation, not a preregistration, and the labels are
deterministic exact-diff labels, not blind human adjudication.

- Population: the 20 strict-wrong replies (Muse in-agent 15, DeepSeek 5),
  same replies for both predictors; both know the reply is strict-wrong.
- Primary r = 9 (most generous of the prior {3,5,7,9} grid),
  placement-value encoding, q = 100003, as in the prior K1 script.
- Taxonomy (primary cause only; form co-occurrence is a secondary tag,
  reported, not scored), from the only cause fields the data carry
  (position weight, colour-only errors, form malformation,
  missing/extra/duplicated): `form_only` (w = 0, malformed),
  `position_drift` (position weight > 0, colour-only = 0, occupancy clean),
  `colour_law_only` (position weight = 0, colour-only > 0),
  `mixed_position_colour` (both > 0), `other` (anything else).
- Syndrome predictor, primary (strict decode-only): syndrome zero →
  `form_only`; successful bounded-distance decode → classify the decoded
  pattern by the same taxonomy; beyond radius → `undiagnosed`, scored
  wrong. Sensitivity (fallback): beyond radius → `position_drift`.
- Violated-constraint predictor: parse the printed shape rules, printed
  colour law, and form constraints (dimensions; one cell per symbol);
  hierarchy shape violations > 0 → `position_drift`, else colour > 0 →
  `colour_law_only`, else form > 0 → `form_only`, else `other`.
  Justification: the colour law is a function of position, so colour
  violations beside shape violations are downstream of displacement.
  Stated consequence: this predictor can never output
  `mixed_position_colour`.
- Scoring: exact-match accuracy x/20 each, difference in pp
  (syndrome − violated), paired exact McNemar, Wilson 95% per accuracy,
  Newcombe paired 95% CI for the difference, majority-class baseline.

## Data and validation (exact)

Files (named in `k1-k7-dynamic-attack-20261220.md`):
`runs/dynamic-attack-tasks-20261219.json`,
`runs/dynamic-attack-muse-20261219.jsonl`,
`runs/dynamic-attack-deepseek1214-20261219.jsonl`, cross-checked against
`runs/k1-k7-dynamic-attack-20261220.json`.

- 20 strict-wrong replies: Muse in-agent 15/15 valid wrong (prior project
  knowledge, not isolated), DeepSeek 5 wrong of 21 valid. One family
  (relational rules), attack-escalation levels, unequal levels per model.
- Rule parser validation: ideal board violates 0 constraints on 30/30
  tasks; every strict-pass reply violates 0 on 16/16; 4,980 printed shape
  rules parsed, 0 unparsed (script asserts). Per-reply w, position weight,
  colour-only count and form flag match the prior K1/K7 JSON on 20/20.
- Labels: `position_drift` 19/20, `form_only` 1/20 (DeepSeek L80-5),
  `colour_law_only` 0/20, `mixed_position_colour` 0/20, `other` 0/20.
  Form co-occurs in 6/19 position-drift replies (secondary tag).
  Colour-law violations co-occur in 16/19 position-drift replies while
  colour-only errors are 0/20 — the hierarchy's premise, confirmed in data:
  displaced symbols keep their ideal colour, which then breaks the colour
  law at the wrong position. Majority baseline (always `position_drift`):
  19/20 = 95%.

## Results

Primary (r = 9, strict decode-only):

- Syndrome: **7/20 = 35%** (Wilson 95% [18.1%, 56.7%]) — predictions:
  `position_drift` 6, `form_only` 1, `undiagnosed` 13.
- Violated-constraint list: **20/20 = 100%** (Wilson 95% [83.9%, 100%]).
- Difference: **−65.0 pp**; paired table (both right / syndrome only /
  violated only / both wrong) = 7 / 0 / 13 / 0; exact McNemar two-sided
  p = 0.000244; Newcombe paired 95% CI for the difference
  [−81.9 pp, −38.0 pp].
- Per model: Muse syndrome 3/15 vs violated 15/15 (−80 pp, discordant
  0 vs 12, p = 0.000488); DeepSeek syndrome 4/5 vs violated 5/5 (−20 pp,
  discordant 0 vs 1, p = 1.0, Newcombe CI [−62.5 pp, +26.4 pp] — includes
  syndrome ahead by more than the 5 pp margin).

Sensitivity (same 20 replies):

| r | strict decode-only | fallback (beyond → position_drift) |
|---|---|---|
| 3 | 2/20 vs 20/20 (−90 pp) | 20/20 vs 20/20 (0 pp) |
| 5 | 5/20 vs 20/20 (−75 pp) | 20/20 vs 20/20 (0 pp) |
| 7 | 6/20 vs 20/20 (−70 pp) | 20/20 vs 20/20 (0 pp) |
| 9 | 7/20 vs 20/20 (−65 pp) | 20/20 vs 20/20 (0 pp) |

Fallback paired CI at every r: [−16.1 pp, +16.1 pp], McNemar p = 1.0
(0 discordant pairs). The fallback is not decoding — it is a
majority-class heuristic riding on the 19/20 label collapse — but K1b as
written ("cause-label accuracy") does not forbid it, and a next-task AUC
predictor would legitimately use beyond-radius as a feature. That is
exactly why the clause cannot be adjudicated from this sample: the two
defensible readings give −65 pp and 0 pp, and neither reading can
produce the +5 pp syndrome win the clause requires, nor a clean kill,
because the label set has effectively one class.

## Why this is not a K1b kill (and not a survival)

1. **Abstention is unspecified in K1b**, and the verdict flips on it
   (−65 pp strict vs 0 pp fallback at r = 9). The strict number is K1a
   restated: 13/20 undiagnosed = the beyond-radius replies already
   counted there (13/19 content-wrong at r = 9). It is not independent
   K1b evidence.
2. **Labels are degenerate**: 19/20 one class, 3 of 5 classes empty, so a
   constant predictor scores 19/20 and no predictor can beat the violated
   list by 5 pp on this sample (ceiling 20/20, list already there). The
   ≥5 pp margin is untestable here by construction.
3. **Labels are not adjudicated**: deterministic exact-diff labels built
   after the aggregate structure was known; no blind raters, no
   inter-rater agreement. Primary-cause scoring also hides the 6/19
   form co-occurrences.
4. **Sample**: n = 20, 2 models, 1 family, attack-biased dense errors,
   Muse in-agent. DeepSeek alone (4/5 vs 5/5) cannot exclude syndrome
   ahead by >5 pp.
5. **Next-task half untouched**: no next-task outcomes were collected;
   AUC +0.03 is untested, not failed.

Surviving statement, exactly: on these 20 replies, syndrome bounded-distance
decode provides no cause diagnosis beyond what K1a already showed (exact
recovery inside radius, silence outside), the violated-constraint list
classifies the primary cause perfectly on a one-class-dominated label set,
and nothing here supports syndrome beating the list. K1b stays **untested**
in the matrix sense; this report is the partial local attempt the matrix
described, with the reason it cannot carry the decision now measured
rather than asserted.

## What a decisive K1b test needs

- **Prespecify before collecting**: taxonomy with classes that actually
  occur, abstention/fallback rule, r and encoding, primary metric
  (cause accuracy and/or next-task AUC), and the ≥5 pp / +0.03 margin.
- **Labels**: blind adjudication by ≥2 raters with agreement reported, or
  a deterministic taxonomy validated against such adjudication; families
  chosen so colour-law, form-only and mixed causes occur at usable rates
  (here 0/20, 1/20, 0/20 — this family at these levels cannot supply
  them). A per-class floor (e.g. ≥50 wrong replies per class) implies
  ≥500 wrong replies if the rarest class is 10% of wrong replies.
- **n for the 5 pp paired margin** (planning arithmetic in the script,
  assumptions not measurements; McNemar, 80% power, two-sided α = 0.05):
  314 wrong replies if 10% of pairs are discordant, 628 if 20%, 942 if
  30%. Order of magnitude: several hundred wrong replies, not 20.
- **Next-task outcomes**: one fresh matched task per wrong reply, failure
  recorded, AUC compared paired (bootstrap/DeLong); similar hundreds.
- **Scope**: ≥3 models, ≥2 families, isolated models (no in-agent
  replies), levels fixed by battery rather than escalated to break.
- **Model calls**: wrong replies needed ÷ wrong-reply rate, plus one
  next task per wrong reply — i.e. a dedicated measurement run, which is
  why K1b is not a local clause. No part of that was run here.

## Limits

One family, attack-escalation bias, Muse in-agent contamination, DeepSeek
provider-route caveats, labels post-aggregate and unadjudicated, violated
predictor structurally unable to output `mixed_position_colour`, syndrome
encoding/radius inherited from the prior K1 simulation rather than a
shipped presentation layer. Headline ruler unchanged; diagnostic only.
No upload; this report and `runs/k1b_local_partial_20261220.py` are the
only new files.
