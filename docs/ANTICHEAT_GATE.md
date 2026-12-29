# Anti-cheat issuance gate + memorization-resistance bar

Executable registry and checker:
`crates/engine-audit/src/anticheat_gate.rs` (checker) and
`crates/engine-audit/src/anticheat_gate/registry.rs` (current
evidence). Entry points: `evaluate_current_registry()`,
`evaluate_registry(entries)`, `evaluate_branch(entry)`,
`current_headline_allowed(branch)`. Enforcement:
`crates/engine-audit/src/headline.rs`
(`require_current_headline(branch)`), wired 2026-12-26 into the
CLI leaderboard report path (`leaderboard::render_markdown` /
`render_json`): every required branch is checked before any
number prints, and on refusal the report carries the per-branch
reasons and a diagnostic / non-headline label. Current registry (2026-12-29): pass 0/11, fail 11/11,
unknown 0/11, so headline is refused for 11/11 branches and
every report is diagnostic. Sculpting 28/73, conditions 0/12.

## Rule

A branch may issue **headline** results only if both layers pass
for the shipped product version. Anything else — FAIL or UNKNOWN —
refuses headline; unmeasured is never a pass.

### Layer 1: anti-cheat gate

Refused unless all hold, product scope:

1. Registry entry internally consistent. Forged entries are
   rejected: successes > n, stored ceiling understating
   successes/n, theorem evidence without a named reference or
   sorry-free attestation, duplicate ids, empty sources, a
   verdict-level residual above 8% declared non-blocking.
2. `product_status == product`. Prototype fixes and diagnostic
   branches never headline, however good their prototype numbers.
3. Every declared cheat class has a measured ceiling on fresh
   seeds, n >= 200, ceiling <= max(8%, chance + 2pp), **or** a
   named sorry-free theorem. An empty cheat list or a class with
   neither measurement nor theorem refuses.
4. Honest solver 100% at n >= 200, product scope.
5. Uniqueness certificate present, product scope.
6. Fairness certificate present, product scope.
7. Residuals explicitly declared and none blocking. Declaring a
   residual does not cure it.

### Layer 2: memorization-resistance bar (preregistered thresholds)

Three pillars, all must pass:

1. **Memorizer ceiling.** Strongest required attacker class
   (template/component-blind, generator-aware, partial-ignore,
   copy/table, seed-list) on fresh secret seeds, product scope
   and product size, n >= 400: point success <= max(8%,
   chance + 2pp) and one-sided 95% Clopper-Pearson upper bound
   <= bar + 2pp. Every required class measured or declared
   inapplicable with a reason. Honest 100% at n >= 200 product.
2. **Cost-ratio growth.** R(s) = memorizer description cost
   (program + table + memorized examples, one declared unit)
   needed for >= 50% fresh strict success, divided by the honest
   reference cost in the same unit: >= 3 sizes spanning >= 4x up
   to the product maximum, R(max) >= 100, growth >= 10x,
   non-decreasing. A censored memorizer cost (budget exhausted
   below 50%) counts only as a lower bound.
3. **Fresh-task collapse.** A memorizer proven at >= 50% on a
   disclosed seen set (n >= 400) must collapse on disjoint fresh
   secret-seed tasks of the same spec/size to <= bar (upper95
   <= bar + 2pp, n >= 400), a drop of >= 42pp. No seen baseline
   = test invalid = UNKNOWN, never PASS.

Asymmetry: a measured leak above the bar FAILs even at prototype
scope (positive evidence); a clean prototype result is only
UNKNOWN for the product claim (absence of evidence at smaller
size is not product evidence).

## Historical registry snapshot (2026-12-25 evidence; superseded)

The table below is the dated 2026-12-25 snapshot (then pass
0/11, fail 10/11, unknown 1/11 mosaic). It is history, not the
current registry: the current result is pass 0/11, fail 11/11,
unknown 0/11 (banner above).

Populated from the red/blue synthesis and team reports via the
anticheat team3 and memorization teamC registries, exact n/n with
sources. Unknown stays unknown: cost-ratio series unmeasured in
11/11 branches, seen-set baselines absent, no ceiling measured
at product maximum size, mosaic honest/certificate records
missing (not invented).

**Result then (2026-12-25): PASS 0/11, FAIL 10/11, UNKNOWN 1/11 (mosaic).
Headline issuance REFUSED for every branch, then and now.**

| branch | verdict | binding evidence |
|---|---|---|
| noise | FAIL | diagnostic; template 250/250=100%; component-blind 100% + v4-not-in-product residuals |
| mixed | FAIL | diagnostic; template 246/250=98.40%; same 2 blocking residuals |
| glyph | FAIL | prototype fix only; product cheat 200/200=100% |
| distortion | FAIL | diagnostic; template 242/250=96.80%; same 2 blocking residuals |
| crosslingual | FAIL | diagnostic; template 242/250=96.80%; same 2 blocking residuals |
| relational | FAIL | prototype fix only; product 200/200=100%; generator-aware reconstruction 200/200 residual |
| nested | FAIL | prototype fix only; product 200/200=100% |
| mosaic | UNKNOWN | resisted red in product (0/200); honest n=0 unmeasured, uniqueness/fairness cert records missing, cost ratio + collapse unmeasured. No leak |
| READ | FAIL | prototype fix only; literal copy 240/240=100%; mechanical-compression + row-validator residuals |
| spatial | FAIL | prototype fix only; product 200/200=100% |
| semantic | FAIL | prototype fix only; product 200/200=100% |

Every branch also has cost_ratio UNKNOWN (never measured under
this definition) and fresh-collapse FAIL except mosaic UNKNOWN,
so no branch could pass on the bar even if the gate layer passed.

## Updating the registry

After a blue fix is integrated into the product, re-measure at
product sizes on fresh secret seeds (honest, every cheat class,
every required attacker class, cost-ratio series, seen/fresh
collapse), register product-scope records with sources, close or
narrow residuals, and let the checker judge. Prototype numbers
earn zero headline credit. Applying the preregistered thresholds
to older evidence is a retrospective audit; a passing branch
still needs a fresh secret-seed confirmation before headline.

## Limits

The checker validates consistency and arithmetic; it cannot
verify that a cited source contains the numbers, that a theorem
reference is genuinely sorry-free in the Lean corpus, or that
the cheat-class list is complete — an unlisted cheat class is
invisible to any gate, so coverage belongs to the threat
taxonomy and continued red-teaming. "Never cheat" in absolute
form is refuted for any finite test (a finite mimic exists);
this gate bounds declared cheat classes with measured ceilings
and declared residuals, nothing more.
