//! Headline enforcement: refusal by default, permit only on PASS.
//!
//! **Decision implemented (2026-12-26).** The anti-cheat /
//! memorization gate ([`crate::anticheat_gate`]) existed but had
//! zero production callers, so the published front page could
//! present the headline as working while the gate passed 0/11.
//! The pending decision is implemented here as *enforced refusal*:
//! headline issuance must obtain a [`HeadlinePermit`], whose fields
//! are private and whose only constructors are the `require_*`
//! functions below. FAIL and UNKNOWN both refuse; a missing,
//! duplicate, or unknown branch refuses; unmeasured degeneracy
//! evidence refuses. There is no silent-pass path and no
//! `Default` permit.
//!
//! **Current state.** [`require_current_headline`] refuses every
//! one of the 11 required branches (0/11 PASS, 11/11 FAIL, per
//! the shipped registry) and
//! [`require_current_registry_headline`] refuses the whole
//! registry. That is the honest state, not a bug: the permit
//! becomes obtainable only when a branch's registry entry passes
//! the gate with product-scope evidence *and* the branch-validity
//! leg below passes (and, for
//! [`require_headline_with_degeneracy`], a passing degeneracy
//! branch sample from [`crate::degeneracy`]).
//!
//! **Branch-validity leg (2026-12-28, Track C).** Anti-cheat /
//! memorization alone no longer mints a permit:
//! [`crate::branch_validity::validity_leg`] must also pass for
//! the same branch -- a measured construct-validity record
//! (declared component, named confounds, partial-ablation
//! evidence under the inherited bar) in the audited shipped
//! validity registry. Today that registry is `Unmeasured` for
//! 11/11 branches, so every refusal names the validity reason
//! *in addition to* the original anti-cheat / memorization
//! reasons, never instead of them. The whole-registry path runs
//! the same leg per branch; there is no permit path around it.
//!
//! **Source binding (2026-12-26, red re-attack C1/C2).** A permit
//! is minted only for an entry that *is* an entry of the audited
//! shipped registry [`CURRENT_REGISTRY`] (pointer identity), never
//! for a caller-constructed or value-copied record, however
//! passing its fields look. Fabricating a registry record with
//! all-passing evidence therefore mints nothing; the only way to
//! a permit is changing the audited registry in source, where the
//! change is reviewed. The headline evaluation entry points are
//! [`evaluate_branch`] / [`evaluate_registry`] /
//! [`evaluate_current_registry`] / [`current_headline_allowed`]
//! in this module, which include the branch-validity leg (red
//! C-A04). The raw anti-cheat evaluation is closed surface
//! (yellow C-repair2 decision 4, repair3 red C3-21):
//! `evaluate_branch_anticheat_only`, its siblings, and the raw
//! composite pieces `anticheat_reasons_anticheat_only` /
//! `memorization_pillars_anticheat_only` in
//! [`crate::anticheat_gate`] are all `pub(crate)`, so no caller
//! outside this crate can evaluate -- or assemble a raw PASS
//! from reasons plus pillars -- without the validity leg; this
//! module (re-exported at the crate root) is the only public
//! evaluation door.
//!
//! **Coordinator wiring (landed 2026-12-26, worker E).** The
//! leaderboard report path (`engine-cli` `leaderboard::render_*`,
//! the CLI `leaderboard` command's only renderers) calls
//! `require_current_headline(branch)` for every required branch
//! *before* printing any number, and on `Err` prints the refusal
//! reasons and labels the whole report diagnostic/non-headline
//! in both Markdown and JSON. Battery issuance labels
//! (`headline: true` protocol flag) are a separate secret-seed
//! protocol marker, not a headline score print.

use crate::anticheat_gate::{
    evaluate_branch_anticheat_only, evaluate_registry_anticheat_only, BranchEntry, BranchVerdict,
    RegistryVerdict, Verdict, CURRENT_REGISTRY, REQUIRED_BRANCHES,
};
use crate::branch_validity::validity_leg;
use crate::degeneracy::BranchDegeneracy;
use std::fmt;

/// Proof that one branch passed the headline gate. Private fields:
/// obtainable only from the `require_*` functions on PASS.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeadlinePermit {
    branch: String,
}

impl HeadlinePermit {
    /// Branch this permit covers (a permit for one branch never
    /// covers another).
    pub fn branch(&self) -> &str {
        &self.branch
    }
    /// True iff this permit covers `branch`.
    pub fn covers(&self, branch: &str) -> bool {
        self.branch == branch
    }
}

/// Headline refusal with named reasons. The default outcome.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeadlineRefusal {
    /// Branch refused (`"*"` for a whole-registry refusal).
    pub branch: String,
    /// Gate verdict when one exists; `None` for unknown/missing.
    pub verdict: Option<Verdict>,
    /// Every named reason; never empty.
    pub reasons: Vec<String>,
}

impl fmt::Display for HeadlineRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "headline REFUSED for {} ({}): {}",
            self.branch,
            self.verdict.map(|v| v.name()).unwrap_or("NO-ENTRY"),
            self.reasons.join("; ")
        )
    }
}

impl std::error::Error for HeadlineRefusal {}

/// True iff `entry` is literally an entry of the audited shipped
/// registry (pointer identity). A fabricated or cloned record with
/// identical fields is not the audited source and mints nothing.
fn is_audited_entry(entry: &BranchEntry) -> bool {
    CURRENT_REGISTRY.iter().any(|e| std::ptr::eq(e, entry))
}

fn source_refusal(entry: &BranchEntry) -> HeadlineRefusal {
    HeadlineRefusal {
        branch: entry.branch.to_string(),
        verdict: None,
        reasons: vec![
            "source-binding: entry is not part of the audited shipped registry              (caller-constructed/copied records cannot mint a headline permit)"
                .to_string(),
        ],
    }
}

fn refusal_from_entry(entry: &BranchEntry) -> Result<HeadlinePermit, HeadlineRefusal> {
    if !is_audited_entry(entry) {
        return Err(source_refusal(entry));
    }
    let v = evaluate_branch_anticheat_only(entry);
    // Third leg (Track C): branch validity for this same branch.
    // Checked unconditionally, and its reasons are appended to --
    // never substituted for -- the anti-cheat / memorization
    // reasons, so a refusal always shows the full picture.
    let validity = validity_leg(entry.branch);
    if v.headline_allowed && validity.is_ok() {
        return Ok(HeadlinePermit {
            branch: entry.branch.to_string(),
        });
    }
    let mut reasons = Vec::new();
    if !v.headline_allowed {
        reasons.extend(v.anticheat_reasons.iter().cloned());
        for p in &v.pillars {
            if p.verdict != Verdict::Pass {
                reasons.push(format!(
                    "memorization pillar {} {}: {}",
                    p.pillar,
                    p.verdict.name(),
                    p.evidence
                ));
            }
        }
    }
    let validity_verdict = match validity {
        Ok(()) => None,
        Err(r) => {
            reasons.extend(r.reasons);
            r.verdict
        }
    };
    if reasons.is_empty() {
        reasons.push("gate did not PASS (no silent pass)".to_string());
    }
    // The refusal verdict is the anti-cheat verdict when that leg
    // blocks; when anti-cheat passes and only validity blocks, it
    // is the validity verdict (never PASS on a refusal).
    let verdict = if v.headline_allowed {
        validity_verdict.unwrap_or(Verdict::Unknown)
    } else {
        v.verdict
    };
    Err(HeadlineRefusal {
        branch: entry.branch.to_string(),
        verdict: Some(verdict),
        reasons,
    })
}

/// Require headline permission for one registry entry. PASS only,
/// and the branch-validity leg must pass for the same branch;
/// FAIL and UNKNOWN refuse with reasons. Source-bound: `entry`
/// must be an entry of the audited shipped registry itself; a
/// caller-constructed passing record refuses (red re-attack C1).
pub fn require_headline(entry: &BranchEntry) -> Result<HeadlinePermit, HeadlineRefusal> {
    refusal_from_entry(entry)
}

/// Require headline permission for one branch of the shipped
/// registry. Unknown branch names refuse.
pub fn require_current_headline(branch: &str) -> Result<HeadlinePermit, HeadlineRefusal> {
    match CURRENT_REGISTRY.iter().find(|e| e.branch == branch) {
        Some(entry) => refusal_from_entry(entry),
        None => Err(HeadlineRefusal {
            branch: branch.to_string(),
            verdict: None,
            reasons: vec![format!(
                "unknown branch (required: {})",
                REQUIRED_BRANCHES.join(", ")
            )],
        }),
    }
}

/// Require headline permission for a whole registry: every required
/// branch must PASS anti-cheat / memorization *and* the
/// branch-validity leg, with no missing or duplicate entries. On
/// success returns one permit per branch, in registry order.
pub fn require_registry_headline(
    entries: &[BranchEntry],
) -> Result<Vec<HeadlinePermit>, HeadlineRefusal> {
    // Source binding: only the audited shipped registry slice
    // itself can mint permits; a fabricated 11-branch registry
    // with all-passing fields refuses whole (red re-attack C2).
    if entries.len() != CURRENT_REGISTRY.len()
        || !std::ptr::eq(entries.as_ptr(), CURRENT_REGISTRY.as_ptr())
    {
        return Err(HeadlineRefusal {
            branch: "*".to_string(),
            verdict: None,
            reasons: vec![
                "source-binding: registry is not the audited shipped registry                  (caller-constructed registries cannot mint headline permits)"
                    .to_string(),
            ],
        });
    }
    let registry = evaluate_registry_anticheat_only(entries);
    // Third leg (Track C) on the whole-registry path too: every
    // branch's validity leg must pass, with reasons appended to
    // -- never covering -- the anti-cheat reasons. Without this,
    // a future anti-cheat PASS would mint 11 permits around the
    // validity leg that `refusal_from_entry` enforces per branch.
    let mut reasons = Vec::new();
    if !registry.headline_allowed {
        for b in &registry.branches {
            if !b.headline_allowed {
                reasons.push(format!("{} {}", b.branch, b.verdict.name()));
                reasons.extend(
                    b.anticheat_reasons
                        .iter()
                        .map(|r| format!("{}: {r}", b.branch)),
                );
            }
        }
    }
    let mut validity_verdict = None;
    let mut validity_failed = false;
    for e in entries {
        if let Err(r) = validity_leg(e.branch) {
            validity_failed = true;
            validity_verdict = validity_verdict.or(r.verdict);
            reasons.extend(r.reasons.iter().map(|x| format!("{}: {x}", e.branch)));
        }
    }
    if !registry.headline_allowed || validity_failed {
        if reasons.is_empty() {
            reasons.push("registry did not PASS (no silent pass)".to_string());
        }
        let verdict = if registry.headline_allowed {
            validity_verdict.unwrap_or(Verdict::Unknown)
        } else {
            Verdict::Fail
        };
        return Err(HeadlineRefusal {
            branch: "*".to_string(),
            verdict: Some(verdict),
            reasons,
        });
    }
    Ok(entries
        .iter()
        .map(|e| HeadlinePermit {
            branch: e.branch.to_string(),
        })
        .collect())
}

/// Require headline permission for the shipped registry as a whole.
/// Currently refuses: 0/11 PASS.
pub fn require_current_registry_headline() -> Result<Vec<HeadlinePermit>, HeadlineRefusal> {
    require_registry_headline(CURRENT_REGISTRY)
}

/// Apply the branch-validity leg to a raw anti-cheat verdict:
/// validity failure forces `headline_allowed = false`, downgrades
/// a PASS verdict to the validity verdict, and appends the named
/// validity reasons (never covering the anti-cheat reasons).
fn apply_validity_leg(mut v: BranchVerdict) -> BranchVerdict {
    if let Err(r) = validity_leg(&v.branch) {
        v.headline_allowed = false;
        if v.verdict == Verdict::Pass {
            v.verdict = r.verdict.unwrap_or(Verdict::Unknown);
        }
        v.anticheat_reasons.extend(r.reasons);
    }
    v
}

/// Source-binding leg for evaluation (2026-12-29, D1): a
/// caller-constructed/copied entry must not evaluate
/// `headline_allowed = true` (or PASS) even if its fabricated
/// evidence passes anti-cheat arithmetic and the validity leg
/// later passes. Only a literal entry of the audited shipped
/// registry can evaluate allowed; anything else is refused
/// with a named source-binding reason, appended to -- never
/// covering -- the other legs' reasons.
fn apply_source_binding(entry: &BranchEntry, mut v: BranchVerdict) -> BranchVerdict {
    if !is_audited_entry(entry) {
        v.headline_allowed = false;
        if v.verdict == Verdict::Pass {
            v.verdict = Verdict::Unknown;
        }
        v.anticheat_reasons.push(
            "source-binding: entry is not part of the audited shipped registry \
             (caller-constructed/copied records cannot evaluate headline-allowed)"
                .to_string(),
        );
    }
    v
}

/// Headline evaluation of one branch entry, **including the
/// branch-validity leg** (red C-A04). This is the evaluation
/// entry point whose `headline_allowed` may be read as a headline
/// decision: anti-cheat / memorization PASS alone is not enough,
/// validity must pass for the same branch, and the entry must be
/// source-bound to the audited shipped registry (D1: fabricated
/// entries evaluate refused with a source-binding reason). Still
/// not a permit --
/// minting requires [`require_headline`] source binding. The
/// raw anti-cheat evaluation behind this is `pub(crate)` and
/// named `*_anticheat_only` (yellow C-repair2 decision 4), so
/// this is the only public evaluation door.
pub fn evaluate_branch(entry: &BranchEntry) -> BranchVerdict {
    apply_source_binding(
        entry,
        apply_validity_leg(evaluate_branch_anticheat_only(entry)),
    )
}

/// Headline evaluation of a whole registry, **including the
/// branch-validity leg per branch** (red C-A04). Duplicate /
/// missing branches refuse as in the raw evaluation, and every
/// branch verdict carries its validity reasons when that leg
/// refuses, and a source-binding reason for any branch without a
/// unique audited registry entry (D1). Not a permit; see
/// [`require_registry_headline`].
pub fn evaluate_registry(entries: &[BranchEntry]) -> RegistryVerdict {
    let raw = evaluate_registry_anticheat_only(entries);
    let branches: Vec<BranchVerdict> = raw
        .branches
        .into_iter()
        .map(apply_validity_leg)
        .map(|v| {
            // Per-branch source binding (D1): the branch verdict
            // is bound only when exactly one entry carries that
            // branch name and it is a literal audited-registry
            // entry. A fabricated registry therefore evaluates
            // refused branch by branch, with the reason named.
            let mut matching = entries.iter().filter(|e| e.branch == v.branch);
            match (matching.next(), matching.next()) {
                (Some(entry), None) => apply_source_binding(entry, v),
                _ => {
                    let mut v = v;
                    v.headline_allowed = false;
                    if v.verdict == Verdict::Pass {
                        v.verdict = Verdict::Unknown;
                    }
                    v.anticheat_reasons.push(
                        "source-binding: branch has no unique audited registry entry \
                         (caller-constructed registries cannot evaluate headline-allowed)"
                            .to_string(),
                    );
                    v
                }
            }
        })
        .collect();
    let headline_allowed = !branches.is_empty() && branches.iter().all(|b| b.headline_allowed);
    RegistryVerdict {
        headline_allowed,
        branches,
    }
}

/// Headline evaluation of the shipped registry, **including the
/// branch-validity leg** (red C-A04). Currently 0/11 allowed.
pub fn evaluate_current_registry() -> RegistryVerdict {
    evaluate_registry(CURRENT_REGISTRY)
}

/// Whether one named branch of the shipped registry may issue
/// headline results, **including the branch-validity leg** and
/// source binding (red C-A04): exactly
/// `require_current_headline(branch).is_ok()`. Unknown branch
/// names refuse. Currently false for 11/11 branches.
pub fn current_headline_allowed(branch: &str) -> bool {
    require_current_headline(branch).is_ok()
}

/// Require headline permission *and* a passing degeneracy branch
/// sample. `None` (degeneracy unmeasured on product generators)
/// refuses as UNKNOWN; a FAIL or UNKNOWN degeneracy verdict
/// refuses with its reasons. This is the wiring that keeps the
/// degeneracy gate from being decorative once product samples
/// exist.
pub fn require_headline_with_degeneracy(
    entry: &BranchEntry,
    degeneracy: Option<&BranchDegeneracy>,
) -> Result<HeadlinePermit, HeadlineRefusal> {
    let permit = refusal_from_entry(entry)?;
    degeneracy_leg(entry.branch, degeneracy)?;
    Ok(permit)
}

/// The degeneracy leg alone, factored out so the branch-binding
/// refusal is regression-testable today, while every registry
/// entry still refuses before this leg is reached in production.
fn degeneracy_leg(
    branch: &str,
    degeneracy: Option<&BranchDegeneracy>,
) -> Result<(), HeadlineRefusal> {
    match degeneracy {
        None => Err(HeadlineRefusal {
            branch: branch.to_string(),
            verdict: Some(Verdict::Unknown),
            reasons: vec![
                "degeneracy branch sample unmeasured (UNKNOWN refuses headline)".to_string(),
            ],
        }),
        // Branch binding (H2): a passing sample minted for a
        // different branch covers nothing here.
        Some(d) if d.branch() != branch => Err(HeadlineRefusal {
            branch: branch.to_string(),
            verdict: Some(Verdict::Unknown),
            reasons: vec![format!(
                "degeneracy sample bound to branch {:?}, not {:?}; a passing sample from another branch is no evidence here",
                d.branch(),
                branch
            )],
        }),
        Some(d) if d.pass() => Ok(()),
        Some(d) => Err(HeadlineRefusal {
            branch: branch.to_string(),
            verdict: Some(d.verdict()),
            reasons: d
                .reasons()
                .iter()
                .map(|r| format!("degeneracy: {r}"))
                .collect(),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::degeneracy::{check_branch_v2, DegeneracyRecord};

    #[test]
    fn current_registry_refuses_every_branch_0_of_11() {
        for branch in REQUIRED_BRANCHES {
            let r = require_current_headline(branch);
            assert!(r.is_err(), "{branch} must refuse");
            let refusal = r.unwrap_err();
            assert_eq!(refusal.branch, branch);
            assert!(!refusal.reasons.is_empty(), "{branch}");
            assert_ne!(refusal.verdict, Some(Verdict::Pass));
        }
        let whole = require_current_registry_headline().unwrap_err();
        assert_eq!(whole.branch, "*");
        assert!(whole.to_string().contains("headline REFUSED"));
    }

    #[test]
    fn validity_leg_refuses_all_11_unmeasured() {
        // Track C flip test: every required branch's refusal must
        // name the branch-validity leg (shipped registry is
        // Unmeasured 11/11) AND keep its original anticheat /
        // memorization reasons (validity must not cover them).
        let mut named = 0usize;
        for branch in REQUIRED_BRANCHES {
            let r = require_current_headline(branch).unwrap_err();
            assert!(
                r.reasons.iter().any(|x| x.contains("branch-validity")),
                "{branch}: no branch-validity reason in {r:?}"
            );
            assert!(
                r.reasons.iter().any(|x| !x.contains("branch-validity")),
                "{branch}: anticheat reasons covered by validity leg in {r:?}"
            );
            named += 1;
        }
        assert_eq!(named, 11);
        // Whole-registry refusal names validity too.
        let whole = require_current_registry_headline().unwrap_err();
        assert!(
            whole.reasons.iter().any(|x| x.contains("branch-validity")),
            "{whole:?}"
        );
    }

    #[test]
    fn unknown_and_empty_refuse_by_default() {
        let r = require_current_headline("no-such-branch").unwrap_err();
        assert_eq!(r.verdict, None);
        assert!(require_registry_headline(&[]).is_err());
    }

    #[test]
    fn degeneracy_unmeasured_or_failing_refuses_even_if_entry_passed() {
        // Use a current (refusing) entry to check ordering, and a
        // synthetic degeneracy sample for the degeneracy leg: the
        // combined call must refuse in every combination available
        // today, with degeneracy reasons named when that leg is
        // reached. (A passing entry fixture lives in
        // anticheat_gate's tests; here the shipped registry is the
        // point: no permit is obtainable from it at all.)
        let entry = &CURRENT_REGISTRY[0];
        assert!(require_headline_with_degeneracy(entry, None).is_err());

        let honest: Vec<DegeneracyRecord> = (0..3000)
            .map(|i| DegeneracyRecord {
                answer: format!("ans-{i}"),
                canonical: Some(format!("ans-{i}")),
                surface_key: Some(format!("surf-{}", i % 100)),
            })
            .collect();
        let passing = check_branch_v2("noise", &honest).unwrap();
        assert!(passing.pass());
        // Degeneracy passes but the gate entry does not: refuse.
        assert!(require_headline_with_degeneracy(entry, Some(&passing)).is_err());

        let degenerate: Vec<DegeneracyRecord> = (0..3000)
            .map(|_| DegeneracyRecord {
                answer: "same".to_string(),
                canonical: Some("same".to_string()),
                surface_key: Some("surf".to_string()),
            })
            .collect();
        let failing = check_branch_v2("noise", &degenerate).unwrap();
        assert_eq!(failing.verdict(), Verdict::Fail);
        assert!(require_headline_with_degeneracy(entry, Some(&failing)).is_err());
    }
    #[test]
    fn fabricated_or_copied_records_mint_no_permit() {
        // Value-copy of a shipped entry: identical fields, wrong
        // source. Must refuse on source-binding, not on verdict.
        let copied = CURRENT_REGISTRY[0];
        let r = require_headline(&copied).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("source-binding")),
            "{r:?}"
        );
        // Fabricated all-passing registry (11 copies renamed to the
        // required branches): evaluation arithmetic may say
        // whatever it says, but no permit is minted.
        let fabricated: Vec<BranchEntry> = REQUIRED_BRANCHES
            .iter()
            .map(|b| {
                let mut e = CURRENT_REGISTRY[0];
                e.branch = b;
                e
            })
            .collect();
        let r = require_registry_headline(&fabricated).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("source-binding")),
            "{r:?}"
        );
        assert!(require_registry_headline(&[]).is_err());
        // Degeneracy leg cannot launder a fabricated entry either.
        let honest: Vec<DegeneracyRecord> = (0..3000)
            .map(|i| DegeneracyRecord {
                answer: format!("ans-{i}"),
                canonical: Some(format!("ans-{i}")),
                surface_key: Some(format!("surf-{}", i % 100)),
            })
            .collect();
        let passing = check_branch_v2("noise", &honest).unwrap();
        assert!(passing.pass());
        assert!(require_headline_with_degeneracy(&copied, Some(&passing)).is_err());
        // The audited registry itself still refuses 11/11 on its
        // merits (source-binding does not change the honest state).
        for branch in REQUIRED_BRANCHES {
            let r = require_current_headline(branch).unwrap_err();
            assert!(
                !r.reasons.iter().any(|x| x.contains("source-binding")),
                "{branch}: {r:?}"
            );
        }
    }

    #[test]
    fn degeneracy_leg_branch_binding_planted() {
        // H2: passing sample minted for "mixed" must not satisfy
        // the degeneracy leg for "noise"; same-branch passing
        // sample does; unmeasured refuses.
        let honest: Vec<DegeneracyRecord> = (0..3000)
            .map(|i| DegeneracyRecord {
                answer: format!("ans-{i}"),
                canonical: Some(format!("ans-{i}")),
                surface_key: Some(format!("surf-{}", i % 100)),
            })
            .collect();
        let mixed = check_branch_v2("mixed", &honest).unwrap();
        assert!(mixed.pass());
        let r = degeneracy_leg("noise", Some(&mixed)).unwrap_err();
        assert!(
            r.reasons.iter().any(|x| x.contains("bound to branch")),
            "{r:?}"
        );
        let noise = check_branch_v2("noise", &honest).unwrap();
        assert!(degeneracy_leg("noise", Some(&noise)).is_ok());
        assert!(degeneracy_leg("noise", None).is_err());
        println!("H2 headline leg: cross-branch pass refused 1/1");
    }

    /// Fabricated entry that passes anti-cheat + memorization
    /// arithmetic (same shape as anticheat_gate's passing fixture).
    fn fabricated_passing_entry(branch: &'static str) -> BranchEntry {
        use crate::anticheat_gate::{
            AttackerClass, CeilingEvidence, CertEvidence, CheatClass, CheatEvidence,
            CollapseEvidence, CostPoint, CostRatioEvidence, CountEvidence, EvidenceKind,
            MemorizationEvidence, ProductStatus, Scope,
        };
        const REQ: &[AttackerClass] = &[
            AttackerClass::TemplateOrComponentBlind,
            AttackerClass::GeneratorAware,
            AttackerClass::PartialIgnore,
            AttackerClass::CopyOrTable,
        ];
        BranchEntry {
            branch,
            claim: "fabricated",
            product_status: ProductStatus::Product,
            cheat_classes: &[
                CheatClass {
                    id: "template",
                    description: "x",
                    evidence: CheatEvidence {
                        kind: EvidenceKind::Measured,
                        scope: Scope::Product,
                        n: 400,
                        successes: 8,
                        ceiling_pct: Some(2.0),
                        chance_pct: Some(0.0),
                        fresh_seeds: true,
                        theorem_ref: None,
                        sorry_free: None,
                        source: "fabricated",
                    },
                },
                CheatClass {
                    id: "seed-list",
                    description: "x",
                    evidence: CheatEvidence {
                        kind: EvidenceKind::Theorem,
                        scope: Scope::Product,
                        n: 0,
                        successes: 0,
                        ceiling_pct: None,
                        chance_pct: None,
                        fresh_seeds: false,
                        theorem_ref: Some("X.y"),
                        sorry_free: Some(true),
                        source: "fabricated",
                    },
                },
            ],
            honest: CountEvidence {
                successes: 400,
                n: 400,
                scope: Scope::Product,
                source: "fab",
            },
            uniqueness_certificate: CertEvidence {
                present: true,
                scope: Scope::Product,
                source: "fab",
            },
            fairness_certificate: CertEvidence {
                present: true,
                scope: Scope::Product,
                source: "fab",
            },
            residuals: &[],
            memorization: MemorizationEvidence {
                required_classes: REQ,
                inapplicable_classes: &[],
                ceiling: Some(CeilingEvidence {
                    attacker_class: AttackerClass::TemplateOrComponentBlind,
                    measured_classes: REQ,
                    successes: 8,
                    n: 400,
                    chance_pct: Some(0.0),
                    scope: Scope::Product,
                    fresh_secret_seeds: true,
                    product_size: true,
                    source: "fab",
                }),
                cost_ratio: Some(CostRatioEvidence {
                    scope: Scope::Product,
                    unit: "bits",
                    series: &[
                        CostPoint {
                            size: 10.0,
                            memorizer_cost: 100.0,
                            honest_cost: 10.0,
                            memorizer_censored: false,
                            is_product_max: false,
                        },
                        CostPoint {
                            size: 20.0,
                            memorizer_cost: 1000.0,
                            honest_cost: 10.0,
                            memorizer_censored: false,
                            is_product_max: false,
                        },
                        CostPoint {
                            size: 40.0,
                            memorizer_cost: 2000.0,
                            honest_cost: 10.0,
                            memorizer_censored: true,
                            is_product_max: true,
                        },
                    ],
                    source: "fab",
                }),
                fresh_collapse: Some(CollapseEvidence {
                    seen: Some((396, 400)),
                    fresh_successes: 8,
                    fresh_n: 400,
                    chance_pct: Some(0.0),
                    scope: Scope::Product,
                    disjoint_secret_fresh: true,
                    source: "fab",
                }),
            },
            notes: "fabricated",
        }
    }

    #[test]
    fn c_a04_evaluate_entry_points_include_validity_leg() {
        // Red C-A04: a fabricated anti-cheat-passing entry must not
        // evaluate headline_allowed=true while validity refuses.
        let entry = fabricated_passing_entry("noise");
        let v = evaluate_branch(&entry);
        assert!(!v.headline_allowed, "{v:?}");
        assert_ne!(v.verdict, Verdict::Pass, "{v:?}");
        assert!(
            v.anticheat_reasons
                .iter()
                .any(|x| x.contains("branch-validity")),
            "{v:?}"
        );
        // D1 planted: fabricated entry also refuses on
        // source-binding at evaluation, not only at permit mint.
        assert!(
            v.anticheat_reasons
                .iter()
                .any(|x| x.contains("source-binding")),
            "{v:?}"
        );
        // Whole fabricated 11-branch registry: same, per branch.
        let fabricated: Vec<BranchEntry> = REQUIRED_BRANCHES
            .iter()
            .map(|b| fabricated_passing_entry(b))
            .collect();
        let r = evaluate_registry(&fabricated);
        assert!(!r.headline_allowed, "{r:?}");
        assert_eq!(r.branches.len(), 11);
        assert!(r.branches.iter().all(|b| !b.headline_allowed
            && b.anticheat_reasons
                .iter()
                .any(|x| x.contains("branch-validity"))
            && b.anticheat_reasons
                .iter()
                .any(|x| x.contains("source-binding"))));
        // Shipped registry: 0/11 allowed, validity named 11/11,
        // and no source-binding reason (entries are audited).
        let current = evaluate_current_registry();
        assert!(!current.headline_allowed);
        assert_eq!(current.branches.len(), 11);
        assert!(current.branches.iter().all(|b| !b.headline_allowed
            && b.anticheat_reasons
                .iter()
                .any(|x| x.contains("branch-validity"))
            && !b
                .anticheat_reasons
                .iter()
                .any(|x| x.contains("source-binding"))));
        for branch in REQUIRED_BRANCHES {
            assert!(!current_headline_allowed(branch), "{branch}");
        }
        assert!(!current_headline_allowed("no-such-branch"));
    }
}
