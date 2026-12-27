//! Degeneracy gate v2: refuse tasks/branches whose ideal answers
//! are so concentrated that a memorizer scores by repeating the
//! most common answer, including camouflaged concentration.
//!
//! **Source.** Isolated round 2026-12-26
//! (`~/workspace/mizan-degeneracy-gate-20261226/SYNTHESIS.md` +
//! `blue/gate.py` + `blue/repair_gate.py`, thresholds locked before
//! measurement, unchanged here): v1 closed explicit degeneracy on
//! 4/6 miniature families but red broke it with surface camouflage
//! (attackers 648/2000..1987/2000 through a passing branch) and it
//! killed honest tasks (single-number answers rejected 3000/3000;
//! broad D3 rejected 2274/4274 mosaic attempts of which 22/2274
//! were degenerate). v2 caught the 4/4 representative attacks,
//! single-number rejection fell 2000/2000 -> 0/2000, mosaic issuance
//! rose 2000/4320 -> 2000/2011. This module is the product port of
//! exactly that v2; it does not move any threshold.
//!
//! **Task check** ([`check_task_v2`]): D1 function image = 1 over
//! the declared input domain; D2v2 all answer leaves one value
//! *and* length >= 2 (a one-element answer is never D2-rejected);
//! D3v2 a zeroing coefficient is zero *and* the wipe is real
//! (image = 1) -- D3v2 is therefore a named subset of D1 in this
//! implementation, declared, as in the isolated round.
//!
//! **Branch check** ([`check_branch_v2`]) over a declared sample
//! (preregistered n = 3000; a smaller sample can never PASS, it is
//! [`Verdict::Unknown`] with the counts shown): unconditional
//! concentration D4 majority > 2%, D5 N_eff = 1/sum(p^2) < 500,
//! D6 top-10 > 10%; C1 the same three on the *canonicalized*
//! answer (surface permutations of one meaning unified before
//! counting, against camouflage by declared surface swap); C2
//! split-sample conditional concentration (first half learns
//! surface-key -> most common answer, second half measures the hit
//! rate; > 8% fails the branch, coverage always reported).
//!
//! **Declaration completeness (never a silent pass).** C1 needs a
//! declared canonical form per record and C2 a declared surface
//! key per record. A record missing either makes the branch
//! [`Verdict::Unknown`] -- refused, exactly like FAIL -- never
//! skipped and never passed on the remaining checks. The v3 round
//! (`~/workspace/mizan-degeneracy-v3-20261226/`, still in progress
//! at integration time, no synthesis) showed v2 falls to 8 further
//! attacks and that a false/incomplete declaration is the load-
//! bearing hole; this port therefore treats undeclared as refused
//! and claims nothing about v3.
//!
//! **Limits (declared, from the synthesis).** Copy-from-prompt
//! (2000/2000) and presentation-order leakage (1333/2000) are
//! separate gates, not degeneracy, and this module does not claim
//! to close them. C1 only catches declared surface swaps; C2 only
//! measures surface buckets repeated inside the sample (coverage
//! is in the report). Cell-by-cell concentration, near-uniform
//! 80/81 answers, and branch-sample seed shopping were measured
//! holes not repaired in v2. Miniature-family evidence does not
//! move the product registry: headline stays refused 0/11 until
//! product generators are measured through this gate (see
//! [`crate::headline`]).

use crate::anticheat_gate::{Verdict, REQUIRED_BRANCHES};
use std::collections::BTreeMap;

/// D4: majority-answer rate above this fails the branch.
pub const D4_MAJORITY_MAX: f64 = 0.02;
/// D5: effective answer count `1/sum(p^2)` below this fails.
pub const D5_NEFF_MIN: f64 = 500.0;
/// D6: top-10 answer mass above this fails the branch.
pub const D6_TOP10_MAX: f64 = 0.10;
/// C2: split-sample conditional hit rate above this fails.
pub const C2_HIT_MAX: f64 = 0.08;
/// Preregistered branch sample size; below it a branch can never
/// PASS (UNKNOWN, refused), whatever the metrics look like.
pub const BRANCH_SAMPLE_MIN_N: usize = 3000;

/// One task's degeneracy verdict. `reject` is D1 or D2v2 or D3v2.
#[derive(Debug, Clone, PartialEq)]
pub struct TaskDegeneracy {
    /// D1: function image size 1 over the declared domain.
    pub d1: bool,
    /// D2v2: all leaves one value and length >= 2.
    pub d2: bool,
    /// D3v2: zeroing coefficient zero and image really wiped (D1).
    pub d3: bool,
    /// Reject the task from issuance.
    pub reject: bool,
    /// Named reasons, empty when admitted.
    pub reasons: Vec<String>,
    /// Distinct outputs over the declared domain sample.
    pub image_size: usize,
    /// Answer leaf count.
    pub answer_len: usize,
}

/// Check one task (v2 semantics, thresholds unchanged).
///
/// `answer_leaves` is the flattened ideal answer; `image_outputs`
/// the function outputs over the declared input domain (or a
/// declared sample of it: two distinct outputs refute D1, one
/// repeated output proves D1 only if the sample is the whole
/// domain -- the declarer's responsibility, as in the source);
/// `zeroing_coeffs` names coefficients that multiply a variable
/// (zero wipes its term). Empty answer or empty image is a typed
/// `Err`, never an admission.
pub fn check_task_v2(
    answer_leaves: &[String],
    image_outputs: &[String],
    zeroing_coeffs: &[(String, i64)],
) -> Result<TaskDegeneracy, String> {
    if answer_leaves.is_empty() {
        return Err("degeneracy: empty answer leaves".to_string());
    }
    if image_outputs.is_empty() {
        return Err("degeneracy: empty image_outputs (declared domain required)".to_string());
    }
    let image_size = image_outputs
        .iter()
        .collect::<std::collections::BTreeSet<_>>()
        .len();
    let d1 = image_size == 1;
    let d2 = answer_leaves.len() >= 2 && answer_leaves.iter().all(|v| v == &answer_leaves[0]);
    let zero_names: Vec<&str> = zeroing_coeffs
        .iter()
        .filter(|(_, v)| *v == 0)
        .map(|(k, _)| k.as_str())
        .collect();
    let d3 = !zero_names.is_empty() && d1;
    let mut reasons = Vec::new();
    if d1 {
        reasons.push("D1:function-image=1".to_string());
    }
    if d2 {
        reasons.push("D2v2:all-leaves-one-value-and-len>=2".to_string());
    }
    if d3 {
        reasons.push(format!(
            "D3v2:zeroing-wipes-for-real={}",
            zero_names.join(",")
        ));
    }
    Ok(TaskDegeneracy {
        d1,
        d2,
        d3,
        reject: d1 || d2 || d3,
        reasons,
        image_size,
        answer_len: answer_leaves.len(),
    })
}

/// Concentration metrics over a sample of ideal answers.
#[derive(Debug, Clone, PartialEq)]
pub struct Concentration {
    /// Sample size.
    pub n: usize,
    /// Distinct answers.
    pub distinct: usize,
    /// Most common answer count.
    pub majority_count: usize,
    /// Majority count / n.
    pub majority_rate: f64,
    /// `1/sum(p^2)`.
    pub n_eff: f64,
    /// Sum of the 10 largest counts.
    pub top10_count: usize,
    /// Top-10 count / n.
    pub top10_rate: f64,
    /// D4 majority > 2%.
    pub d4: bool,
    /// D5 N_eff < 500.
    pub d5: bool,
    /// D6 top-10 > 10%.
    pub d6: bool,
}

impl Concentration {
    /// True iff none of D4/D5/D6 fires.
    pub fn pass(&self) -> bool {
        !(self.d4 || self.d5 || self.d6)
    }
    fn reasons(&self, prefix: &str) -> Vec<String> {
        let mut r = Vec::new();
        if self.d4 {
            r.push(format!(
                "{prefix}D4:majority {}/{} > 2%",
                self.majority_count, self.n
            ));
        }
        if self.d5 {
            r.push(format!("{prefix}D5:N_eff {:.2} < 500", self.n_eff));
        }
        if self.d6 {
            r.push(format!(
                "{prefix}D6:top10 {}/{} > 10%",
                self.top10_count, self.n
            ));
        }
        r
    }
}

/// Concentration of a non-empty answer sample.
pub fn concentration(answers: &[String]) -> Result<Concentration, String> {
    if answers.is_empty() {
        return Err("degeneracy: empty concentration sample".to_string());
    }
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for a in answers {
        *counts.entry(a.as_str()).or_insert(0) += 1;
    }
    let mut ranked: Vec<usize> = counts.values().copied().collect();
    ranked.sort_unstable_by(|a, b| b.cmp(a));
    let n = answers.len();
    let majority_count = ranked[0];
    let top10_count: usize = ranked.iter().take(10).sum();
    let sum_p2: f64 = counts
        .values()
        .map(|c| (*c as f64 / n as f64).powi(2))
        .sum();
    // D5 boundary decided exactly, not by float: N_eff =
    // n^2 / sum(c^2), so N_eff < 500 iff 500*sum(c^2) > n^2.
    // (Float sum_p2 put the exact-500 case a hair below the bar
    // and killed an honest sample: red re-attack A4b.)
    let sum_c2: u128 = counts.values().map(|c| (*c as u128) * (*c as u128)).sum();
    let d5_exact = 500u128 * sum_c2 > (n as u128) * (n as u128);
    let c = Concentration {
        n,
        distinct: counts.len(),
        majority_count,
        majority_rate: majority_count as f64 / n as f64,
        n_eff: 1.0 / sum_p2,
        top10_count,
        top10_rate: top10_count as f64 / n as f64,
        d4: false,
        d5: false,
        d6: false,
    };
    Ok(Concentration {
        d4: c.majority_rate > D4_MAJORITY_MAX,
        d5: d5_exact,
        d6: c.top10_rate > D6_TOP10_MAX,
        ..c
    })
}

/// One branch-sample record. `canonical` (C1) and `surface_key`
/// (C2) are declarations: `None` on any record makes the branch
/// UNKNOWN/refused, never a silent pass on the other checks.
#[derive(Debug, Clone, PartialEq)]
pub struct DegeneracyRecord {
    /// Ideal answer (stable string form).
    pub answer: String,
    /// Canonicalized answer: declared surface permutations of one
    /// meaning unified. `None` = undeclared.
    pub canonical: Option<String>,
    /// Declared surface key an attacker could condition on.
    /// `None` = undeclared.
    pub surface_key: Option<String>,
}

/// C2 split-sample conditional concentration result.
#[derive(Debug, Clone, PartialEq)]
pub struct ConditionalSplit {
    /// Learn-half size.
    pub learn_n: usize,
    /// Eval-half size.
    pub eval_n: usize,
    /// Distinct surface buckets learned.
    pub buckets_learned: usize,
    /// Eval records whose surface key was seen in the learn half.
    pub eval_covered: usize,
    /// Eval hits of the learned surface->majority guess.
    pub hits: usize,
    /// Hits / eval_n.
    pub hit_rate: f64,
    /// True iff hit_rate <= 8% (coverage reported separately; low
    /// coverage weakens this check, it never strengthens a pass
    /// claim beyond the declared buckets).
    pub pass: bool,
}

/// C2: first half learns surface-key -> most common answer (ties:
/// lexicographically smallest, declared; the isolated Python used
/// insertion order), second half measures the hit rate.
pub fn conditional_split(records: &[DegeneracyRecord]) -> Result<ConditionalSplit, String> {
    if records.len() < 2 {
        return Err("degeneracy: conditional split needs >= 2 records".to_string());
    }
    if records.iter().any(|r| r.surface_key.is_none()) {
        return Err("degeneracy: undeclared surface_key (C2 cannot run)".to_string());
    }
    let half = records.len() / 2;
    let (learn, eval) = records.split_at(half);
    let mut buckets: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    for r in learn {
        *buckets
            .entry(r.surface_key.as_deref().unwrap())
            .or_default()
            .entry(r.answer.as_str())
            .or_insert(0) += 1;
    }
    let majority_of: BTreeMap<&str, &str> = buckets
        .iter()
        .map(|(k, counts)| {
            // BTreeMap order + strict >: smallest answer among ties.
            let mut best: Option<(&str, usize)> = None;
            for (ans, count) in counts {
                if best.is_none_or(|(_, bc)| *count > bc) {
                    best = Some((ans, *count));
                }
            }
            (*k, best.unwrap().0)
        })
        .collect();
    let eval_covered = eval
        .iter()
        .filter(|r| majority_of.contains_key(r.surface_key.as_deref().unwrap()))
        .count();
    let hits = eval
        .iter()
        .filter(|r| majority_of.get(r.surface_key.as_deref().unwrap()) == Some(&r.answer.as_str()))
        .count();
    let hit_rate = hits as f64 / eval.len() as f64;
    Ok(ConditionalSplit {
        learn_n: learn.len(),
        eval_n: eval.len(),
        buckets_learned: majority_of.len(),
        eval_covered,
        hits,
        hit_rate,
        pass: hit_rate <= C2_HIT_MAX,
    })
}

/// Branch degeneracy verdict with every sub-check shown.
///
/// **Sealed (red measure 2026-12-26, H2).** Fields are private;
/// the only constructor is [`check_branch_v2`], which binds the
/// verdict to a named required branch and to a SHA-256
/// fingerprint of the exact sample records. Before this seal a
/// literal `BranchDegeneracy { verdict: Pass, n: 0, .. }`
/// returned `pass() == true` with no sample at all, and a
/// passing sample from branch X satisfied the degeneracy leg
/// for any branch. `pass()` additionally re-checks internal
/// consistency (full sample, all sub-checks present and
/// passing, no missing declarations, no reasons), so even a
/// future internal construction bug cannot mint a pass from
/// inconsistent parts.
#[derive(Debug, Clone, PartialEq)]
pub struct BranchDegeneracy {
    branch: String,
    sample_fingerprint: String,
    verdict: Verdict,
    n: usize,
    unconditional: Concentration,
    canonical: Option<Concentration>,
    conditional: Option<ConditionalSplit>,
    missing_canonical: usize,
    missing_surface_key: usize,
    reasons: Vec<String>,
}

impl BranchDegeneracy {
    /// Branch this verdict was minted for; it covers no other.
    pub fn branch(&self) -> &str {
        &self.branch
    }
    /// SHA-256 over the length-prefixed sample records
    /// (answer/canonical/surface_key, in order): the exact
    /// sample this verdict is evidence about.
    pub fn sample_fingerprint(&self) -> &str {
        &self.sample_fingerprint
    }
    /// Pass only when every check ran and passed on a full
    /// sample; Fail on positive concentration evidence; Unknown
    /// when the sample is short or a declaration is missing.
    /// Unknown refuses exactly like Fail.
    pub fn verdict(&self) -> Verdict {
        self.verdict
    }
    /// Sample size.
    pub fn n(&self) -> usize {
        self.n
    }
    /// Unconditional D4/D5/D6.
    pub fn unconditional(&self) -> &Concentration {
        &self.unconditional
    }
    /// C1 canonical concentration; `None` when undeclared.
    pub fn canonical(&self) -> Option<&Concentration> {
        self.canonical.as_ref()
    }
    /// C2 conditional split; `None` when undeclared.
    pub fn conditional(&self) -> Option<&ConditionalSplit> {
        self.conditional.as_ref()
    }
    /// Records missing a canonical declaration.
    pub fn missing_canonical(&self) -> usize {
        self.missing_canonical
    }
    /// Records missing a surface-key declaration.
    pub fn missing_surface_key(&self) -> usize {
        self.missing_surface_key
    }
    /// Named refusal reasons; empty only on PASS.
    pub fn reasons(&self) -> &[String] {
        &self.reasons
    }
    /// True only for a consistent PASS: verdict Pass, full
    /// preregistered sample, every sub-check present and
    /// passing, no missing declarations, no reasons.
    pub fn pass(&self) -> bool {
        self.verdict == Verdict::Pass
            && self.n >= BRANCH_SAMPLE_MIN_N
            && self.unconditional.pass()
            && self.canonical.as_ref().is_some_and(|c| c.pass())
            && self.conditional.as_ref().is_some_and(|c| c.pass)
            && self.missing_canonical == 0
            && self.missing_surface_key == 0
            && self.reasons.is_empty()
    }
}

/// SHA-256 fingerprint of a branch sample: branch name plus
/// every record's answer/canonical/surface_key, length-prefixed
/// so field boundaries are unambiguous and a missing
/// declaration differs from an empty one.
fn sample_fingerprint(branch: &str, records: &[DegeneracyRecord]) -> String {
    fn push(buf: &mut Vec<u8>, value: Option<&str>) {
        match value {
            None => buf.push(0),
            Some(v) => {
                buf.push(1);
                buf.extend_from_slice(&(v.len() as u64).to_le_bytes());
                buf.extend_from_slice(v.as_bytes());
            }
        }
    }
    let mut buf = Vec::new();
    push(&mut buf, Some(branch));
    buf.extend_from_slice(&(records.len() as u64).to_le_bytes());
    for r in records {
        push(&mut buf, Some(&r.answer));
        push(&mut buf, r.canonical.as_deref());
        push(&mut buf, r.surface_key.as_deref());
    }
    engine_core::sha256_hex(&buf)
}

/// Branch check v2: unconditional + C1 + C2, declaration-complete,
/// full preregistered sample required for PASS. `branch` must be
/// one of [`REQUIRED_BRANCHES`]; the minted verdict is bound to
/// that branch and to the sample fingerprint, and covers no
/// other branch or sample.
pub fn check_branch_v2(
    branch: &str,
    records: &[DegeneracyRecord],
) -> Result<BranchDegeneracy, String> {
    if !REQUIRED_BRANCHES.contains(&branch) {
        return Err(format!(
            "degeneracy: unknown branch {branch:?} (required: {})",
            REQUIRED_BRANCHES.join(", ")
        ));
    }
    if records.is_empty() {
        return Err("degeneracy: empty branch sample".to_string());
    }
    let answers: Vec<String> = records.iter().map(|r| r.answer.clone()).collect();
    let unconditional = concentration(&answers)?;
    let missing_canonical = records.iter().filter(|r| r.canonical.is_none()).count();
    let missing_surface_key = records.iter().filter(|r| r.surface_key.is_none()).count();
    let canonical = if missing_canonical == 0 {
        let canon: Vec<String> = records
            .iter()
            .map(|r| r.canonical.clone().unwrap())
            .collect();
        Some(concentration(&canon)?)
    } else {
        None
    };
    let conditional = if missing_surface_key == 0 && records.len() >= 2 {
        Some(conditional_split(records)?)
    } else {
        None
    };

    let mut reasons = Vec::new();
    reasons.extend(unconditional.reasons("unconditional:"));
    if let Some(c) = &canonical {
        reasons.extend(c.reasons("C1-canonical:"));
    }
    if let Some(c) = &conditional {
        if !c.pass {
            reasons.push(format!(
                "C2-conditional:hits {}/{} > 8% (covered {}/{})",
                c.hits, c.eval_n, c.eval_covered, c.eval_n
            ));
        }
    }
    let positive_fail = !reasons.is_empty();
    if records.len() < BRANCH_SAMPLE_MIN_N {
        reasons.push(format!(
            "insufficient-sample:{}/{} (branch PASS needs the preregistered sample)",
            records.len(),
            BRANCH_SAMPLE_MIN_N
        ));
    }
    if missing_canonical > 0 {
        reasons.push(format!(
            "undeclared-canonical:{}/{} records (C1 cannot run; refused, not skipped)",
            missing_canonical,
            records.len()
        ));
    }
    if missing_surface_key > 0 {
        reasons.push(format!(
            "undeclared-surface-key:{}/{} records (C2 cannot run; refused, not skipped)",
            missing_surface_key,
            records.len()
        ));
    }
    let verdict = if positive_fail {
        Verdict::Fail
    } else if reasons.is_empty() {
        Verdict::Pass
    } else {
        Verdict::Unknown
    };
    Ok(BranchDegeneracy {
        branch: branch.to_string(),
        sample_fingerprint: sample_fingerprint(branch, records),
        verdict,
        n: records.len(),
        unconditional,
        canonical,
        conditional,
        missing_canonical,
        missing_surface_key,
        reasons,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(v: &str) -> String {
        v.to_string()
    }

    /// Honest diverse sample: 3000 distinct answers, declared
    /// canonical = answer, surface keys cycling 100 buckets whose
    /// answers never repeat, so C2 hits 0.
    fn honest(n: usize) -> Vec<DegeneracyRecord> {
        (0..n)
            .map(|i| DegeneracyRecord {
                answer: format!("ans-{i}"),
                canonical: Some(format!("ans-{i}")),
                surface_key: Some(format!("surf-{}", i % 100)),
            })
            .collect()
    }

    #[test]
    fn task_v2_honest_and_single_number_admitted() {
        // Single-number answer: D2v2 must not reject (v1 killed
        // these 3000/3000; v2 rejection 0/2000).
        let t = check_task_v2(&[s("42")], &[s("1"), s("2"), s("42")], &[]).unwrap();
        assert!(!t.reject, "{t:?}");
        // Zero coefficient without a real wipe: admitted (broad D3
        // rejected 2274/4274 mosaic attempts, 22/2274 degenerate).
        let t = check_task_v2(&[s("a"), s("b")], &[s("x"), s("y")], &[(s("k"), 0)]).unwrap();
        assert!(!t.reject && !t.d3, "{t:?}");
    }

    #[test]
    fn task_v2_planted_degeneracy_rejected() {
        // D1: constant function.
        let t = check_task_v2(&[s("a"), s("b")], &[s("z"), s("z"), s("z")], &[]).unwrap();
        assert!(t.reject && t.d1);
        // D2v2: uniform multi-leaf answer.
        let t = check_task_v2(&[s("a"), s("a"), s("a")], &[s("x"), s("y")], &[]).unwrap();
        assert!(t.reject && t.d2);
        // D3v2: zeroing coefficient with a real wipe.
        let t = check_task_v2(&[s("a"), s("b")], &[s("z")], &[(s("k"), 0)]).unwrap();
        assert!(t.reject && t.d3);
        // Empty inputs are errors, never admissions.
        assert!(check_task_v2(&[], &[s("x")], &[]).is_err());
        assert!(check_task_v2(&[s("a")], &[], &[]).is_err());
    }

    #[test]
    fn branch_honest_diverse_passes() {
        let b = check_branch_v2("noise", &honest(3000)).unwrap();
        assert_eq!(b.verdict(), Verdict::Pass, "{:?}", b.reasons());
        assert!(b.pass());
        assert_eq!(b.unconditional().majority_count, 1);
        assert_eq!(b.conditional().unwrap().hits, 0);
    }

    #[test]
    fn branch_explicit_concentration_fails() {
        // 50% one answer: unconditional D4/D5/D6 fire.
        let mut records = honest(3000);
        for r in records.iter_mut().take(1500) {
            r.answer = s("same");
            r.canonical = Some(s("same"));
        }
        let b = check_branch_v2("noise", &records).unwrap();
        assert_eq!(b.verdict(), Verdict::Fail);
        assert!(b
            .reasons()
            .iter()
            .any(|r| r.starts_with("unconditional:D4")));
    }

    #[test]
    fn branch_camouflaged_swap_caught_by_c1_only() {
        // 1000 surface forms of
        // one canonical meaning: unconditional passes, C1 fails.
        let records: Vec<DegeneracyRecord> = (0..3000)
            .map(|i| DegeneracyRecord {
                answer: format!("form-{}", i % 1000),
                canonical: Some(s("one-meaning")),
                surface_key: Some(format!("surf-{i}")),
            })
            .collect();
        let b = check_branch_v2("noise", &records).unwrap();
        assert_eq!(b.verdict(), Verdict::Fail);
        assert!(b.unconditional().pass(), "{:?}", b.unconditional());
        assert!(b.reasons().iter().any(|r| r.starts_with("C1-canonical:D4")));
    }

    #[test]
    fn branch_conditional_buckets_caught_by_c2_only() {
        // 1000 surface buckets, each bucket's answer fixed, 1000
        // distinct answers: unconditional majority 0.1% (pass),
        // canonical = answer (pass), C2 hit rate 100% (fail).
        let records: Vec<DegeneracyRecord> = (0..3000)
            .map(|i| {
                let bucket = i % 1000;
                DegeneracyRecord {
                    answer: format!("ans-{bucket}"),
                    canonical: Some(format!("ans-{bucket}")),
                    surface_key: Some(format!("surf-{bucket}")),
                }
            })
            .collect();
        let b = check_branch_v2("noise", &records).unwrap();
        assert_eq!(b.verdict(), Verdict::Fail);
        assert!(b.unconditional().pass(), "{:?}", b.unconditional());
        let c2 = b.conditional().unwrap();
        assert_eq!((c2.hits, c2.eval_n), (1500, 1500));
        assert!(b.reasons().iter().any(|r| r.starts_with("C2-conditional")));
    }

    #[test]
    fn branch_undeclared_or_short_is_unknown_refused() {
        // Missing canonical on 1/3000: UNKNOWN, never PASS.
        let mut records = honest(3000);
        records[0].canonical = None;
        let b = check_branch_v2("noise", &records).unwrap();
        assert_eq!(b.verdict(), Verdict::Unknown);
        assert!(!b.pass());
        assert_eq!(b.missing_canonical(), 1);
        // Missing surface key everywhere: UNKNOWN.
        let mut records = honest(3000);
        for r in &mut records {
            r.surface_key = None;
        }
        let b = check_branch_v2("noise", &records).unwrap();
        assert_eq!(b.verdict(), Verdict::Unknown);
        assert!(b.conditional().is_none());
        // Short honest sample: UNKNOWN (insufficient), not PASS.
        let b = check_branch_v2("noise", &honest(2999)).unwrap();
        assert_eq!(b.verdict(), Verdict::Unknown);
        assert!(b
            .reasons
            .iter()
            .any(|r| r.starts_with("insufficient-sample")));
        // Empty sample is an error.
        assert!(check_branch_v2("noise", &[]).is_err());
    }
    #[test]
    fn neff_exactly_500_is_not_d5_and_just_below_is() {
        // 500 answers x 6 = 3000: N_eff exactly 500, honest at the
        // boundary (red re-attack A4b killed this by float error).
        let at: Vec<String> = (0..3000).map(|i| format!("ans-{}", i % 500)).collect();
        let c = concentration(&at).unwrap();
        assert!((c.n_eff - 500.0).abs() < 1e-6, "n_eff {}", c.n_eff);
        assert!(!c.d5, "exact 500 must not fire D5: {c:?}");
        assert!(c.pass(), "{c:?}");
        // One answer doubled (499 distinct, one count 12, rest 6,
        // n=3000): N_eff = 3000^2/(499*36+144-36) < 500, D5 fires.
        let mut below: Vec<String> = (0..3000).map(|i| format!("ans-{}", i % 500)).collect();
        for r in below.iter_mut().filter(|r| *r == "ans-499") {
            *r = "ans-0".to_string();
        }
        let c2 = concentration(&below).unwrap();
        assert!(c2.n_eff < 500.0, "n_eff {}", c2.n_eff);
        assert!(c2.d5, "below 500 must fire D5: {c2:?}");
        // Full branch at exact boundary with unique surface keys:
        // C2 coverage 0 hits, PASS (no honest kill).
        let records: Vec<DegeneracyRecord> = (0..3000)
            .map(|i| DegeneracyRecord {
                answer: format!("ans-{}", i % 500),
                canonical: Some(format!("ans-{}", i % 500)),
                surface_key: Some(format!("surf-{i}")),
            })
            .collect();
        let b = check_branch_v2("noise", &records).unwrap();
        assert_eq!(b.verdict(), Verdict::Pass, "{:?}", b.reasons());
    }

    #[test]
    fn sealed_branch_binding_and_fingerprint() {
        // H2 planted faults: a passing sample minted for one
        // branch names that branch and its exact sample; it
        // cannot be relabelled (private fields, no constructor
        // outside check_branch_v2 -- the literal that passed
        // before no longer compiles outside this module).
        let records = honest(3000);
        let b = check_branch_v2("noise", &records).unwrap();
        assert!(b.pass());
        assert_eq!(b.branch(), "noise");
        assert_eq!(b.n(), 3000);
        assert_eq!(b.sample_fingerprint().len(), 64);
        // Same sample, other branch: different fingerprint,
        // verdict bound to that branch only.
        let other = check_branch_v2("mixed", &records).unwrap();
        assert_eq!(other.branch(), "mixed");
        assert_ne!(b.sample_fingerprint(), other.sample_fingerprint());
        // One record changed: fingerprint changes.
        let mut changed = records.clone();
        changed[0].answer = s("different");
        changed[0].canonical = Some(s("different"));
        let c = check_branch_v2("noise", &changed).unwrap();
        assert_ne!(b.sample_fingerprint(), c.sample_fingerprint());
        // Unknown branch refuses; empty sample refuses.
        assert!(check_branch_v2("no-such-branch", &records).is_err());
        assert!(check_branch_v2("", &records).is_err());
        // A short sample can never pass, whatever it contains.
        assert!(!check_branch_v2("noise", &honest(10)).unwrap().pass());
        println!("H2 planted: branch/sample binding 6/6");
    }
}
