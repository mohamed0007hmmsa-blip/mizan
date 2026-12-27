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
//! one of the 11 required branches (0/11 PASS: 10 FAIL, 1 UNKNOWN
//! mosaic, per the shipped registry) and
//! [`require_current_registry_headline`] refuses the whole
//! registry. That is the honest state, not a bug: the permit
//! becomes obtainable only when a branch's registry entry passes
//! the gate with product-scope evidence (and, for
//! [`require_headline_with_degeneracy`], a passing degeneracy
//! branch sample from [`crate::degeneracy`]).
//!
//! **Source binding (2026-12-26, red re-attack C1/C2).** A permit
//! is minted only for an entry that *is* an entry of the audited
//! shipped registry [`CURRENT_REGISTRY`] (pointer identity), never
//! for a caller-constructed or value-copied record, however
//! passing its fields look. Fabricating a registry record with
//! all-passing evidence therefore mints nothing; the only way to
//! a permit is changing the audited registry in source, where the
//! change is reviewed. [`crate::anticheat_gate::evaluate_branch`]
//! remains a pure diagnostic evaluation of a caller-supplied
//! record: its `headline_allowed` bool is arithmetic on that
//! record, not an attestation, and no permit follows from it.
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
    evaluate_branch, evaluate_registry, BranchEntry, Verdict, CURRENT_REGISTRY, REQUIRED_BRANCHES,
};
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
    let v = evaluate_branch(entry);
    if v.headline_allowed {
        return Ok(HeadlinePermit {
            branch: entry.branch.to_string(),
        });
    }
    let mut reasons = v.anticheat_reasons.clone();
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
    if reasons.is_empty() {
        reasons.push("gate did not PASS (no silent pass)".to_string());
    }
    Err(HeadlineRefusal {
        branch: entry.branch.to_string(),
        verdict: Some(v.verdict),
        reasons,
    })
}

/// Require headline permission for one registry entry. PASS only;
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
/// branch must PASS, with no missing or duplicate entries. On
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
    let registry = evaluate_registry(entries);
    if !registry.headline_allowed {
        let mut reasons = Vec::new();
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
        if reasons.is_empty() {
            reasons.push("registry did not PASS (no silent pass)".to_string());
        }
        return Err(HeadlineRefusal {
            branch: "*".to_string(),
            verdict: Some(Verdict::Fail),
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
}
