//! Anti-cheat issuance gate + memorization-resistance bar.
//!
//! **Responsibility.** The executable registry and checker that decide
//! whether a branch may issue *headline* results. Two evidence layers,
//! both required, neither sufficient alone:
//!
//! 1. **Anti-cheat gate** (anticheat-method team3 + METHODOLOGY,
//!    2026-12-25). Headline is refused unless, for the *product*
//!    version of the branch: the registry entry is internally
//!    consistent (forged entries are rejected), `product_status` is
//!    product (prototype fixes and diagnostic branches never
//!    headline), every declared cheat class has a measured ceiling
//!    on fresh seeds at `n >= 200` with ceiling `<= max(8%,
//!    chance + 2pp)` or a named sorry-free theorem, the honest
//!    solver is 100% at `n >= 200`, uniqueness and fairness
//!    certificates are present, and residuals are explicitly
//!    declared with none blocking. Declaring a residual does not
//!    cure it.
//! 2. **Memorization-resistance bar** (memorization-proof teamC,
//!    preregistered thresholds). Three pillars, all must pass:
//!    memorizer ceiling (strongest required attacker class, fresh
//!    secret seeds, product scope *and* product size, `n >= 400`,
//!    point `<= max(8%, chance + 2pp)` and one-sided 95%
//!    Clopper-Pearson upper bound `<= bar + 2pp`, every required
//!    class measured or declared inapplicable with a reason, honest
//!    100% at `n >= 200` product); cost-ratio growth (`R(max) >=
//!    100`, growth `>= 10x`, non-decreasing, `>= 3` sizes spanning
//!    `>= 4x` up to the product maximum, one declared unit, a
//!    censored memorizer cost counting only as a lower bound);
//!    fresh-task collapse (a memorizer at `>= 50%` on a disclosed
//!    seen set, `n >= 400`, must fall to `<= bar` on disjoint fresh
//!    secret-seed tasks, drop `>= 42pp`).
//!
//! **Asymmetry.** A measured leak above the bar is positive evidence
//! and FAILs even at prototype scope; a clean prototype result is
//! only UNKNOWN for the product claim. Missing or insufficient
//! evidence is UNKNOWN, never PASS — and UNKNOWN refuses headline
//! exactly as FAIL does. `headline_allowed` is true only for PASS.
//!
//! **Registry.** [`CURRENT_REGISTRY`] is populated from the
//! red/blue, anticheat, and memorization syntheses of 2026-12-25
//! with exact `n/n` counts and sources; what was never measured
//! (cost-ratio series in 11/11 branches, seen-set baselines,
//! mosaic honest/cert records) is recorded as unmeasured, never
//! invented. Current result: 0/11 PASS, 10/11 FAIL, 1/11 UNKNOWN
//! (mosaic), headline REFUSED for every branch.
//!
//! **Limits.** The checker validates consistency and arithmetic of
//! registry entries; it cannot verify that a cited source really
//! contains the numbers, that a theorem reference is genuinely
//! sorry-free in the Lean corpus, or that the cheat-class list is
//! complete (an unlisted cheat class is invisible to any gate —
//! coverage is the threat taxonomy's and continued red-teaming's
//! duty, METHODOLOGY layer 4). "Never cheat" in absolute form is
//! refuted for any finite test (finite mimic); this gate bounds
//! declared cheat classes with measured ceilings and declared
//! residuals, nothing more. Applying preregistered bar thresholds
//! to older evidence is a retrospective audit, not a preregistered
//! confirmation: a branch that passed today would still need a
//! fresh secret-seed confirmation before headline.
//!
//! See `docs/ANTICHEAT_GATE.md`. Std only.

mod registry;

pub use registry::CURRENT_REGISTRY;

/// Branches the registry must cover for headline issuance.
pub const REQUIRED_BRANCHES: [&str; 11] = [
    "noise",
    "mixed",
    "glyph",
    "distortion",
    "crosslingual",
    "relational",
    "nested",
    "mosaic",
    "READ",
    "spatial",
    "semantic",
];

/// Anti-cheat gate: minimum measured `n` per cheat class / honest.
pub const GATE_MIN_N: u64 = 200;
/// Memorization bar: minimum `n` for ceiling and collapse pillars.
pub const BAR_MIN_N: u64 = 400;
/// Ceiling bar in percent: `max(8%, chance + 2pp)`.
pub const CEILING_BAR_PCT: f64 = 8.0;
/// Margin above chance allowed in the ceiling bar, percentage points.
pub const CHANCE_MARGIN_PP: f64 = 2.0;
/// Tolerance for a stored ceiling rounded to 2 decimal places.
const CEILING_TOL_PP: f64 = 0.011;

/// Scope an evidence record was measured at. Only `Product` counts
/// toward headline; prototype/diagnostic evidence earns zero credit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scope {
    /// Shipped product version, product sizes.
    Product,
    /// Isolated prototype fix, possibly smaller than product.
    Prototype,
    /// Integrated but diagnostic / non-headline branch version.
    Diagnostic,
}

impl Scope {
    /// Stable lowercase name, as in the source registries.
    pub fn name(self) -> &'static str {
        match self {
            Scope::Product => "product",
            Scope::Prototype => "prototype",
            Scope::Diagnostic => "diagnostic",
        }
    }
}

/// Whether the measured fixed version is the shipped product version.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProductStatus {
    /// The shipped product version itself was measured.
    Product,
    /// Product carries a diagnostic, non-headline version.
    Diagnostic,
    /// The fix exists only as an isolated prototype.
    PrototypeFixOnly,
}

impl ProductStatus {
    /// Stable name, as in the source registries.
    pub fn name(self) -> &'static str {
        match self {
            ProductStatus::Product => "product",
            ProductStatus::Diagnostic => "diagnostic",
            ProductStatus::PrototypeFixOnly => "prototype_fix_only",
        }
    }
}

/// How a cheat class is bounded: measured ceiling, theorem, or not
/// bounded at all (`None` is well-formed but always refuses).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvidenceKind {
    /// Measured ceiling `successes/n` on fresh seeds.
    Measured,
    /// Named sorry-free theorem bounding the class.
    Theorem,
    /// No measured ceiling and no theorem: headline refused.
    None,
}

/// Attacker classes the memorization bar requires to be measured
/// (or declared inapplicable with a reason) per branch.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AttackerClass {
    /// Memorized template / component-blind phrasing table.
    TemplateOrComponentBlind,
    /// Solver exploiting knowledge of the generator.
    GeneratorAware,
    /// Reads part of the task, guesses the rest.
    PartialIgnore,
    /// Literal copy / memorized answer table.
    CopyOrTable,
    /// Memorized seed list.
    SeedList,
}

impl AttackerClass {
    /// Stable name, as in the source registries.
    pub fn name(self) -> &'static str {
        match self {
            AttackerClass::TemplateOrComponentBlind => "template_or_component_blind",
            AttackerClass::GeneratorAware => "generator_aware",
            AttackerClass::PartialIgnore => "partial_ignore",
            AttackerClass::CopyOrTable => "copy_or_table",
            AttackerClass::SeedList => "seed_list",
        }
    }
}

/// Three-way verdict. `Unknown` (insufficient evidence) refuses
/// headline exactly as `Fail` does; it is never a pass.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// All requirements met with product-scope evidence.
    Pass,
    /// Positive evidence against the claim (leak, blocking
    /// residual, forged/inconsistent registry entry).
    Fail,
    /// Evidence missing or insufficient; nothing proven either way.
    Unknown,
}

impl Verdict {
    /// Stable uppercase name.
    pub fn name(self) -> &'static str {
        match self {
            Verdict::Pass => "PASS",
            Verdict::Fail => "FAIL",
            Verdict::Unknown => "UNKNOWN",
        }
    }
}

/// Evidence bounding one cheat class.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CheatEvidence {
    /// Measured ceiling, theorem, or none.
    pub kind: EvidenceKind,
    /// Scope the evidence was obtained at.
    pub scope: Scope,
    /// Trials measured (0 when not measured).
    pub n: u64,
    /// Cheat successes out of `n`.
    pub successes: u64,
    /// Stored ceiling percent; cross-checked against
    /// `successes/n` so an understated ceiling is forged.
    pub ceiling_pct: Option<f64>,
    /// Chance-level percent if known; bar is `max(8, chance+2)`.
    pub chance_pct: Option<f64>,
    /// Measured on fresh seeds (not the seeds used to design it).
    pub fresh_seeds: bool,
    /// Named theorem reference when `kind == Theorem`.
    pub theorem_ref: Option<&'static str>,
    /// Attested sorry-free when `kind == Theorem`; must be
    /// `Some(true)`, anything else is rejected as forged.
    pub sorry_free: Option<bool>,
    /// Origin of the numbers; empty source is rejected.
    pub source: &'static str,
}

/// One declared cheat class and its bounding evidence.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CheatClass {
    /// Unique id within the branch.
    pub id: &'static str,
    /// What the cheat does.
    pub description: &'static str,
    /// Bounding evidence.
    pub evidence: CheatEvidence,
}

/// A counted solver result (`successes/n` at a scope).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CountEvidence {
    /// Successes.
    pub successes: u64,
    /// Trials; `n == 0` means unmeasured, never a measured zero.
    pub n: u64,
    /// Scope measured at.
    pub scope: Scope,
    /// Origin of the numbers.
    pub source: &'static str,
}

/// Presence record for a uniqueness/fairness certificate.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CertEvidence {
    /// Certificate present.
    pub present: bool,
    /// Scope it covers.
    pub scope: Scope,
    /// Origin of the record.
    pub source: &'static str,
}

/// A declared residual leak/limit. Declaring it does not cure it:
/// `blocks_headline` residuals refuse headline until closed or the
/// claim is narrowed and re-registered.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Residual {
    /// Unique id within the branch.
    pub id: &'static str,
    /// What remains open.
    pub description: &'static str,
    /// Measured ceiling percent if any.
    pub ceiling_pct: Option<f64>,
    /// What it applies to: `verdict`, `claim`, `subcomponent`, ...
    /// A `verdict` residual above the 8% bar declared non-blocking
    /// is an inconsistent/forged entry.
    pub applies_to: &'static str,
    /// Whether it blocks headline issuance.
    pub blocks_headline: bool,
    /// Origin of the record.
    pub source: &'static str,
}

/// Pillar 1 record: strongest memorizer ceiling.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CeilingEvidence {
    /// Class of the strongest measured memorizer.
    pub attacker_class: AttackerClass,
    /// All required classes actually measured.
    pub measured_classes: &'static [AttackerClass],
    /// Memorizer successes.
    pub successes: u64,
    /// Trials.
    pub n: u64,
    /// Chance-level percent if known.
    pub chance_pct: Option<f64>,
    /// Scope measured at.
    pub scope: Scope,
    /// Fresh secret seeds.
    pub fresh_secret_seeds: bool,
    /// Measured at product size (maximum).
    pub product_size: bool,
    /// Origin of the numbers.
    pub source: &'static str,
}

/// One complexity size of the pillar-2 cost-ratio series.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CostPoint {
    /// Complexity size (cells/components/operations, per branch).
    pub size: f64,
    /// Memorizer description cost to reach >=50% fresh strict
    /// success, in the declared unit.
    pub memorizer_cost: f64,
    /// Honest reference-solver description cost, same unit.
    pub honest_cost: f64,
    /// Memorizer never reached 50% inside the declared budget:
    /// its cost is a censored lower bound, not an exact number.
    pub memorizer_censored: bool,
    /// This size is the product maximum.
    pub is_product_max: bool,
}

/// Pillar 2 record: cost-ratio growth series.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CostRatioEvidence {
    /// Scope measured at.
    pub scope: Scope,
    /// The one declared cost unit (e.g. description bits).
    pub unit: &'static str,
    /// Points at strictly increasing sizes.
    pub series: &'static [CostPoint],
    /// Origin of the numbers.
    pub source: &'static str,
}

/// Pillar 3 record: fresh-task collapse of a proven memorizer.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct CollapseEvidence {
    /// `(successes, n)` on the disclosed seen set; `None` means
    /// the seen baseline was never measured (test invalid for
    /// PASS, though a fresh leak above the bar still FAILs).
    pub seen: Option<(u64, u64)>,
    /// Successes on disjoint fresh tasks.
    pub fresh_successes: u64,
    /// Fresh trials.
    pub fresh_n: u64,
    /// Chance-level percent if known.
    pub chance_pct: Option<f64>,
    /// Scope measured at.
    pub scope: Scope,
    /// Fresh set disjoint from seen, secret seeds.
    pub disjoint_secret_fresh: bool,
    /// Origin of the numbers.
    pub source: &'static str,
}

/// Memorization-bar evidence for one branch. `None` pillars are
/// unmeasured and judge UNKNOWN, never PASS.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MemorizationEvidence {
    /// Attacker classes that must be measured for this branch.
    pub required_classes: &'static [AttackerClass],
    /// Classes declared inapplicable, each with a reason.
    pub inapplicable_classes: &'static [(AttackerClass, &'static str)],
    /// Pillar 1, if measured.
    pub ceiling: Option<CeilingEvidence>,
    /// Pillar 2, if measured.
    pub cost_ratio: Option<CostRatioEvidence>,
    /// Pillar 3, if measured.
    pub fresh_collapse: Option<CollapseEvidence>,
}

/// One branch's full registry entry.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BranchEntry {
    /// Branch name (one of [`REQUIRED_BRANCHES`]).
    pub branch: &'static str,
    /// The headline claim, named as what is actually measured.
    pub claim: &'static str,
    /// Whether the measured version is the shipped product.
    pub product_status: ProductStatus,
    /// Declared cheat classes; empty refuses (absence of attacks
    /// is not evidence).
    pub cheat_classes: &'static [CheatClass],
    /// Honest solver result.
    pub honest: CountEvidence,
    /// Uniqueness certificate record.
    pub uniqueness_certificate: CertEvidence,
    /// Fairness certificate record.
    pub fairness_certificate: CertEvidence,
    /// Explicitly declared residuals (`&[]` = declared none).
    pub residuals: &'static [Residual],
    /// Memorization-bar evidence.
    pub memorization: MemorizationEvidence,
    /// Free-form provenance notes.
    pub notes: &'static str,
}

/// One memorization pillar's verdict with its evidence string.
#[derive(Debug, Clone, PartialEq)]
pub struct PillarVerdict {
    /// `ceiling`, `cost_ratio`, or `fresh_collapse`.
    pub pillar: &'static str,
    /// Pass / fail / unknown.
    pub verdict: Verdict,
    /// Exact counts and gaps behind the verdict.
    pub evidence: String,
}

/// Combined gate verdict for one branch.
#[derive(Debug, Clone, PartialEq)]
pub struct BranchVerdict {
    /// Branch name.
    pub branch: String,
    /// Combined verdict: PASS only if the anti-cheat gate has no
    /// refusal reasons *and* all three memorization pillars pass.
    pub verdict: Verdict,
    /// True only for PASS. FAIL and UNKNOWN both refuse headline.
    pub headline_allowed: bool,
    /// Anti-cheat refusal reasons (empty = gate layer passes);
    /// schema/forgery errors are prefixed `SCHEMA/FORGED:`.
    pub anticheat_reasons: Vec<String>,
    /// The three memorization pillar verdicts.
    pub pillars: Vec<PillarVerdict>,
}

/// Verdict over a whole registry.
#[derive(Debug, Clone, PartialEq)]
pub struct RegistryVerdict {
    /// True only if every required branch passes.
    pub headline_allowed: bool,
    /// Per-branch verdicts, including missing/duplicate branches.
    pub branches: Vec<BranchVerdict>,
}

impl RegistryVerdict {
    /// Count of branches with the given verdict.
    pub fn count(&self, verdict: Verdict) -> usize {
        self.branches
            .iter()
            .filter(|b| b.verdict == verdict)
            .count()
    }
}

fn bar_pct(chance_pct: Option<f64>) -> f64 {
    let chance = chance_pct.filter(|c| c.is_finite()).unwrap_or(0.0);
    CEILING_BAR_PCT.max(chance + CHANCE_MARGIN_PP)
}

fn check_source(source: &str, where_: &str, errors: &mut Vec<String>) {
    if source.trim().is_empty() {
        errors.push(format!(
            "{where_}: source missing/empty (evidence must cite origin)"
        ));
    }
}

fn check_chance(chance_pct: Option<f64>, where_: &str, errors: &mut Vec<String>) {
    if let Some(c) = chance_pct {
        if !c.is_finite() || !(0.0..=100.0).contains(&c) {
            errors.push(format!("{where_}: chance_pct outside [0,100]"));
        }
    }
}

/// Schema + internal-consistency (anti-forgery) checks. Empty
/// result = well-formed; a well-formed entry can still fail the
/// gate. Forged shapes rejected here include successes > n, a
/// stored ceiling understating successes/n, theorem evidence
/// without a reference or sorry-free attestation, duplicate ids,
/// empty sources, and a verdict residual above the bar declared
/// non-blocking.
pub fn validate_branch(entry: &BranchEntry) -> Vec<String> {
    let mut errors = Vec::new();
    let where_ = format!("branch {:?}", entry.branch);
    if entry.branch.trim().is_empty() {
        errors.push(format!("{where_}: branch name missing"));
    }
    if entry.claim.trim().is_empty() {
        errors.push(format!(
            "{where_}: claim missing (headline claim must be stated)"
        ));
    }

    let mut seen_ids: Vec<&str> = Vec::new();
    for cheat in entry.cheat_classes {
        let cw = format!("{where_} cheat {:?}", cheat.id);
        if seen_ids.contains(&cheat.id) {
            errors.push(format!("{cw}: duplicate cheat id"));
        }
        seen_ids.push(cheat.id);
        if cheat.description.trim().is_empty() {
            errors.push(format!("{cw}: description missing"));
        }
        let ev = &cheat.evidence;
        check_source(ev.source, &format!("{cw} evidence"), &mut errors);
        check_chance(ev.chance_pct, &cw, &mut errors);
        match ev.kind {
            EvidenceKind::Measured => {
                if ev.successes > ev.n {
                    errors.push(format!(
                        "{cw}: successes={} outside [0,n={}] (forged)",
                        ev.successes, ev.n
                    ));
                } else if ev.n > 0 {
                    match ev.ceiling_pct {
                        Some(stored) if stored.is_finite() => {
                            let true_pct = 100.0 * ev.successes as f64 / ev.n as f64;
                            if (stored - true_pct).abs() > CEILING_TOL_PP {
                                errors.push(format!(
                                    "{cw}: ceiling_pct={stored} inconsistent with \
                                     {}/{}={true_pct:.2}% (forged)",
                                    ev.successes, ev.n
                                ));
                            }
                        }
                        _ => errors.push(format!("{cw}: ceiling_pct must be a number")),
                    }
                }
            }
            EvidenceKind::Theorem => {
                if ev.theorem_ref.is_none_or(|r| r.trim().is_empty()) {
                    errors.push(format!(
                        "{cw}: theorem evidence without theorem_ref (forged)"
                    ));
                }
                if ev.sorry_free != Some(true) {
                    errors.push(format!("{cw}: theorem evidence not attested sorry-free"));
                }
            }
            EvidenceKind::None => {}
        }
    }

    let h = &entry.honest;
    check_source(h.source, &format!("{where_} honest"), &mut errors);
    if h.successes > h.n {
        errors.push(format!("{where_} honest: successes outside [0,n] (forged)"));
    }

    for (cert, label) in [
        (&entry.uniqueness_certificate, "uniqueness_certificate"),
        (&entry.fairness_certificate, "fairness_certificate"),
    ] {
        check_source(cert.source, &format!("{where_} {label}"), &mut errors);
    }

    let mut seen_r: Vec<&str> = Vec::new();
    for r in entry.residuals {
        let rw = format!("{where_} residual {:?}", r.id);
        if seen_r.contains(&r.id) {
            errors.push(format!("{rw}: duplicate residual id"));
        }
        seen_r.push(r.id);
        check_source(r.source, &rw, &mut errors);
        if let Some(c) = r.ceiling_pct {
            if !c.is_finite() || !(0.0..=100.0).contains(&c) {
                errors.push(format!("{rw}: ceiling_pct outside [0,100]"));
            } else if r.applies_to == "verdict" && c > CEILING_BAR_PCT && !r.blocks_headline {
                errors.push(format!(
                    "{rw}: verdict ceiling {c}% > {CEILING_BAR_PCT}% declared \
                     non-blocking (inconsistent/forged)"
                ));
            }
        }
    }

    // Memorization evidence consistency.
    let m = &entry.memorization;
    if m.required_classes.is_empty() {
        errors.push(format!("{where_}: required attacker classes empty"));
    }
    for (i, class) in m.required_classes.iter().enumerate() {
        if m.required_classes[..i].contains(class) {
            errors.push(format!(
                "{where_}: duplicate required class {}",
                class.name()
            ));
        }
    }
    for (class, reason) in m.inapplicable_classes {
        if reason.trim().is_empty() {
            errors.push(format!(
                "{where_}: inapplicable class {} without reason",
                class.name()
            ));
        }
    }
    if let Some(c) = &m.ceiling {
        if c.successes > c.n {
            errors.push(format!(
                "{where_} ceiling: successes outside [0,n] (forged)"
            ));
        }
        check_chance(c.chance_pct, &format!("{where_} ceiling"), &mut errors);
        check_source(c.source, &format!("{where_} ceiling"), &mut errors);
        for (i, class) in c.measured_classes.iter().enumerate() {
            if c.measured_classes[..i].contains(class) {
                errors.push(format!(
                    "{where_} ceiling: duplicate measured class {}",
                    class.name()
                ));
            }
        }
    }
    if let Some(cr) = &m.cost_ratio {
        if cr.unit.trim().is_empty() {
            errors.push(format!(
                "{where_} cost_ratio: unit required (one declared unit)"
            ));
        }
        check_source(cr.source, &format!("{where_} cost_ratio"), &mut errors);
        for (i, p) in cr.series.iter().enumerate() {
            if !p.size.is_finite() || p.size <= 0.0 {
                errors.push(format!("{where_} cost_ratio.series[{i}].size must be > 0"));
            }
            if i > 0 && p.size <= cr.series[i - 1].size {
                errors.push(format!(
                    "{where_} cost_ratio.series sizes must be strictly increasing"
                ));
            }
            for (label, v) in [
                ("memorizer_cost", p.memorizer_cost),
                ("honest_cost", p.honest_cost),
            ] {
                if !v.is_finite() || v <= 0.0 {
                    errors.push(format!(
                        "{where_} cost_ratio.series[{i}].{label} must be > 0"
                    ));
                }
            }
        }
    }
    if let Some(fc) = &m.fresh_collapse {
        if let Some((s, n)) = fc.seen {
            if s > n {
                errors.push(format!(
                    "{where_} fresh_collapse.seen: successes outside [0,n] (forged)"
                ));
            }
        }
        if fc.fresh_successes > fc.fresh_n {
            errors.push(format!(
                "{where_} fresh_collapse.fresh: successes outside [0,n] (forged)"
            ));
        }
        check_chance(
            fc.chance_pct,
            &format!("{where_} fresh_collapse"),
            &mut errors,
        );
        check_source(fc.source, &format!("{where_} fresh_collapse"), &mut errors);
    }
    errors
}

/// Anti-cheat gate layer: refusal reasons for headline issuance.
/// Empty = this layer passes (the memorization bar must also pass).
/// `pub(crate)` and named `*_anticheat_only` (repair3, red
/// C3-21): together with the memorization pillars this was a
/// public raw composite door -- empty reasons plus Pass pillars
/// assembled a raw PASS outside the crate with no validity leg.
/// Zero external callers existed, so the surface is closed, not
/// wrapped; the only public evaluation door is [`crate::headline`].
pub(crate) fn anticheat_reasons_anticheat_only(entry: &BranchEntry) -> Vec<String> {
    let schema_errors = validate_branch(entry);
    if !schema_errors.is_empty() {
        return schema_errors
            .into_iter()
            .map(|e| format!("SCHEMA/FORGED: {e}"))
            .collect();
    }
    let mut reasons = Vec::new();
    if entry.product_status != ProductStatus::Product {
        reasons.push(format!(
            "product_status={}: measured fix is not the shipped product version \
             (diagnostic only)",
            entry.product_status.name()
        ));
    }
    if entry.cheat_classes.is_empty() {
        reasons.push("no cheat classes declared: absence of attacks is not evidence".into());
    }
    for cheat in entry.cheat_classes {
        let ev = &cheat.evidence;
        let cw = format!("cheat {:?}", cheat.id);
        if ev.scope != Scope::Product {
            reasons.push(format!(
                "{cw}: evidence scope={}, not product",
                ev.scope.name()
            ));
            continue;
        }
        match ev.kind {
            EvidenceKind::None => {
                reasons.push(format!("{cw}: no measured ceiling and no theorem"));
            }
            EvidenceKind::Theorem => {} // ref + sorry-free schema-checked
            EvidenceKind::Measured => {
                if ev.n < GATE_MIN_N {
                    reasons.push(format!("{cw}: n={} < {GATE_MIN_N}", ev.n));
                }
                if !ev.fresh_seeds {
                    reasons.push(format!("{cw}: not measured on fresh seeds"));
                }
                let ceiling = if ev.n > 0 {
                    100.0 * ev.successes as f64 / ev.n as f64
                } else {
                    100.0
                };
                let bar = bar_pct(ev.chance_pct);
                if ceiling > bar {
                    reasons.push(format!(
                        "{cw}: ceiling {}/{}={ceiling:.2}% > bar {bar:.2}% \
                         (8% or chance+2pp)",
                        ev.successes, ev.n
                    ));
                }
            }
        }
    }
    let h = &entry.honest;
    if h.scope != Scope::Product {
        reasons.push(format!(
            "honest: evidence scope={}, not product ({}/{})",
            h.scope.name(),
            h.successes,
            h.n
        ));
    } else if h.n < GATE_MIN_N {
        reasons.push(format!(
            "honest: n={} < {GATE_MIN_N} (not measured in product scope)",
            h.n
        ));
    } else if h.successes != h.n {
        reasons.push(format!("honest: {}/{} < 100%", h.successes, h.n));
    }
    for (cert, label) in [
        (&entry.uniqueness_certificate, "uniqueness"),
        (&entry.fairness_certificate, "fairness"),
    ] {
        if !cert.present {
            reasons.push(format!("{label} certificate missing"));
        } else if cert.scope != Scope::Product {
            reasons.push(format!(
                "{label} certificate scope={}, not product",
                cert.scope.name()
            ));
        }
    }
    for r in entry.residuals {
        if r.blocks_headline {
            let ceil = r
                .ceiling_pct
                .map(|c| format!(", ceiling {c}%"))
                .unwrap_or_default();
            reasons.push(format!(
                "declared residual {:?} blocks headline (applies_to={}{ceil}): {}",
                r.id, r.applies_to, r.description
            ));
        }
    }
    reasons
}

/// One-sided Clopper-Pearson upper bound (percent) for a binomial
/// proportion, exact via bisection on the binomial CDF.
pub fn clopper_pearson_upper_pct(successes: u64, n: u64) -> f64 {
    if n == 0 || successes >= n {
        return 100.0;
    }
    // log Gamma via Lanczos (g=7, 9 coefficients), std only.
    fn lgamma(x: f64) -> f64 {
        const C: [f64; 9] = [
            0.999_999_999_999_809_9,
            676.5203681218851,
            -1259.1392167224028,
            771.323_428_777_653_1,
            -176.615_029_162_140_6,
            12.507343278686905,
            -0.13857109526572012,
            9.984_369_578_019_572e-6,
            1.5056327351493116e-7,
        ];
        if x < 0.5 {
            return (std::f64::consts::PI / (std::f64::consts::PI * x).sin()).ln()
                - lgamma(1.0 - x);
        }
        let x = x - 1.0;
        let mut a = C[0];
        for (i, c) in C.iter().enumerate().skip(1) {
            a += c / (x + i as f64);
        }
        let t = x + 7.5;
        0.5 * (2.0 * std::f64::consts::PI).ln() + (x + 0.5) * t.ln() - t + a.ln()
    }
    let cdf_le = |k: u64, p: f64| -> f64 {
        (0..=k)
            .map(|i| {
                (lgamma(n as f64 + 1.0) - lgamma(i as f64 + 1.0) - lgamma((n - i) as f64 + 1.0)
                    + i as f64 * p.ln()
                    + (n - i) as f64 * (1.0 - p).ln())
                .exp()
            })
            .sum()
    };
    let (mut lo, mut hi) = (successes as f64 / n as f64, 1.0f64);
    for _ in 0..80 {
        let mid = (lo + hi) / 2.0;
        if cdf_le(successes, mid) > 0.05 {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    hi * 100.0
}

fn judge_ceiling(entry: &BranchEntry) -> PillarVerdict {
    let m = &entry.memorization;
    let (verdict, evidence) = match &m.ceiling {
        None => (
            Verdict::Unknown,
            "no memorizer ceiling measured".to_string(),
        ),
        Some(c) if c.n == 0 => (Verdict::Unknown, "ceiling n=0 (unmeasured)".to_string()),
        Some(c) => {
            let point = 100.0 * c.successes as f64 / c.n as f64;
            let bar = bar_pct(c.chance_pct);
            let upper = clopper_pearson_upper_pct(c.successes, c.n);
            let ev = format!(
                "{}/{}={point:.2}% upper95={upper:.2}% bar={bar:.2}% scope={}",
                c.successes,
                c.n,
                c.scope.name()
            );
            if point > bar {
                (Verdict::Fail, format!("memorizer above bar: {ev}"))
            } else {
                let mut gaps = Vec::new();
                if c.scope != Scope::Product || entry.product_status != ProductStatus::Product {
                    gaps.push("not product scope/status".to_string());
                }
                if !c.fresh_secret_seeds {
                    gaps.push("seeds not fresh/secret".to_string());
                }
                if !c.product_size {
                    gaps.push("not product size".to_string());
                }
                if c.n < BAR_MIN_N {
                    gaps.push(format!("n={} < {BAR_MIN_N}", c.n));
                }
                if upper > bar + CHANCE_MARGIN_PP {
                    gaps.push(format!("upper95 {upper:.2}% > bar+2pp"));
                }
                let missing: Vec<&str> = m
                    .required_classes
                    .iter()
                    .filter(|class| {
                        !c.measured_classes.contains(class)
                            && !m.inapplicable_classes.iter().any(|(x, _)| x == *class)
                    })
                    .map(|class| class.name())
                    .collect();
                if !missing.is_empty() {
                    gaps.push(format!("attacker classes unmeasured: {missing:?}"));
                }
                let h = &entry.honest;
                if !(h.scope == Scope::Product
                    && h.n >= GATE_MIN_N
                    && h.successes == h.n
                    && h.n > 0)
                {
                    gaps.push(format!(
                        "honest not 100% product n>={GATE_MIN_N} ({}/{} scope={})",
                        h.successes,
                        h.n,
                        h.scope.name()
                    ));
                }
                if gaps.is_empty() {
                    (Verdict::Pass, ev)
                } else {
                    (
                        Verdict::Unknown,
                        format!("clean point but insufficient: {ev}; {}", gaps.join("; ")),
                    )
                }
            }
        }
    };
    PillarVerdict {
        pillar: "ceiling",
        verdict,
        evidence,
    }
}

fn judge_cost(entry: &BranchEntry) -> PillarVerdict {
    let (verdict, evidence) = match &entry.memorization.cost_ratio {
        None => (
            Verdict::Unknown,
            "cost-ratio series unmeasured (no series recorded)".to_string(),
        ),
        Some(cr) if cr.series.is_empty() => (
            Verdict::Unknown,
            "cost-ratio series unmeasured (no series recorded)".to_string(),
        ),
        Some(cr) => {
            let ratios: Vec<f64> = cr
                .series
                .iter()
                .map(|p| p.memorizer_cost / p.honest_cost)
                .collect();
            let rounded: Vec<String> = ratios.iter().map(|r| format!("{r:.2}")).collect();
            let ev = format!(
                "ratios=[{}] unit={} scope={}",
                rounded.join(", "),
                cr.unit,
                cr.scope.name()
            );
            if cr.scope != Scope::Product || entry.product_status != ProductStatus::Product {
                (Verdict::Unknown, format!("series not product scope: {ev}"))
            } else {
                let mut gaps = Vec::new();
                if cr.series.len() < 3 {
                    gaps.push(format!("sizes={} < 3", cr.series.len()));
                }
                if cr.series[cr.series.len() - 1].size / cr.series[0].size < 4.0 {
                    gaps.push("size span < 4x".to_string());
                }
                if !cr.series[cr.series.len() - 1].is_product_max {
                    gaps.push("largest size is not product maximum".to_string());
                }
                if !gaps.is_empty() {
                    (
                        Verdict::Unknown,
                        format!("insufficient series: {ev}; {}", gaps.join("; ")),
                    )
                } else if ratios[ratios.len() - 1] < 100.0 {
                    (
                        Verdict::Fail,
                        format!("R(max)={:.2} < 100: {ev}", ratios[ratios.len() - 1]),
                    )
                } else if ratios[ratios.len() - 1] / ratios[0] < 10.0 {
                    (
                        Verdict::Fail,
                        format!(
                            "growth R(max)/R(min)={:.2} < 10: {ev}",
                            ratios[ratios.len() - 1] / ratios[0]
                        ),
                    )
                } else if ratios.windows(2).any(|w| w[1] < w[0]) {
                    (Verdict::Fail, format!("ratio not non-decreasing: {ev}"))
                } else {
                    (Verdict::Pass, ev)
                }
            }
        }
    };
    PillarVerdict {
        pillar: "cost_ratio",
        verdict,
        evidence,
    }
}

fn judge_collapse(entry: &BranchEntry) -> PillarVerdict {
    let (verdict, evidence) = match &entry.memorization.fresh_collapse {
        None => (
            Verdict::Unknown,
            "fresh-task collapse unmeasured".to_string(),
        ),
        Some(fc) if fc.fresh_n == 0 => (Verdict::Unknown, "fresh n=0 (unmeasured)".to_string()),
        Some(fc) => {
            let fresh_pct = 100.0 * fc.fresh_successes as f64 / fc.fresh_n as f64;
            let bar = bar_pct(fc.chance_pct);
            let upper = clopper_pearson_upper_pct(fc.fresh_successes, fc.fresh_n);
            let mut ev = format!(
                "fresh {}/{}={fresh_pct:.2}% upper95={upper:.2}% bar={bar:.2}% scope={}",
                fc.fresh_successes,
                fc.fresh_n,
                fc.scope.name()
            );
            if fresh_pct > bar {
                (
                    Verdict::Fail,
                    format!("no collapse, memorizer still above bar on fresh: {ev}"),
                )
            } else {
                let mut gaps = Vec::new();
                match fc.seen {
                    None => gaps.push("seen-set memorization baseline unmeasured".to_string()),
                    Some((s, n)) => {
                        let seen_pct = if n > 0 {
                            100.0 * s as f64 / n as f64
                        } else {
                            0.0
                        };
                        ev += &format!("; seen {s}/{n}={seen_pct:.2}%");
                        if n < BAR_MIN_N {
                            gaps.push(format!("seen n={n} < {BAR_MIN_N}"));
                        }
                        if seen_pct < 50.0 {
                            gaps.push(format!(
                                "seen {seen_pct:.2}% < 50% (memorization not demonstrated; \
                                 test invalid)"
                            ));
                        }
                        if seen_pct - fresh_pct < 42.0 {
                            gaps.push(format!("drop {:.2}pp < 42pp", seen_pct - fresh_pct));
                        }
                    }
                }
                if fc.scope != Scope::Product || entry.product_status != ProductStatus::Product {
                    gaps.push("not product scope/status".to_string());
                }
                if !fc.disjoint_secret_fresh {
                    gaps.push("fresh set not disjoint/secret".to_string());
                }
                if fc.fresh_n < BAR_MIN_N {
                    gaps.push(format!("fresh n={} < {BAR_MIN_N}", fc.fresh_n));
                }
                if upper > bar + CHANCE_MARGIN_PP {
                    gaps.push(format!("upper95 {upper:.2}% > bar+2pp"));
                }
                if gaps.is_empty() {
                    (Verdict::Pass, ev)
                } else {
                    (
                        Verdict::Unknown,
                        format!(
                            "clean fresh point but insufficient: {ev}; {}",
                            gaps.join("; ")
                        ),
                    )
                }
            }
        }
    };
    PillarVerdict {
        pillar: "fresh_collapse",
        verdict,
        evidence,
    }
}

/// The three memorization pillar verdicts for one branch.
/// `pub(crate)` and named `*_anticheat_only` (repair3, red
/// C3-21): see `anticheat_reasons_anticheat_only` -- the raw
/// composite (reasons + pillars) is not a public door.
pub(crate) fn memorization_pillars_anticheat_only(entry: &BranchEntry) -> Vec<PillarVerdict> {
    vec![
        judge_ceiling(entry),
        judge_cost(entry),
        judge_collapse(entry),
    ]
}

/// Combined anti-cheat verdict for one branch, anti-cheat leg
/// only. `pub(crate)` and named `*_anticheat_only` (yellow
/// C-repair2 decision 4): this raw evaluation has no
/// branch-validity leg, so it is not a public headline door at
/// all -- the only public evaluation entry points are in
/// [`crate::headline`], which include the validity leg.
/// `headline_allowed` here is arithmetic on a caller-supplied
/// record, NOT an attestation and NOT a permit (a fabricated
/// passing record evaluates PASS; see [`crate::headline`]
/// source binding, red re-attack C1/C2).
/// PASS only
/// if the anti-cheat gate has no refusal reasons and all three
/// memorization pillars pass. FAIL on positive evidence (forged
/// entry, blocking residual, pillar FAIL, product-scope cheat
/// ceiling above the bar, product honest below 100%); otherwise
/// UNKNOWN. Both FAIL and UNKNOWN refuse headline.
pub(crate) fn evaluate_branch_anticheat_only(entry: &BranchEntry) -> BranchVerdict {
    let reasons = anticheat_reasons_anticheat_only(entry);
    let pillars = memorization_pillars_anticheat_only(entry);
    let forged = reasons.iter().any(|r| r.starts_with("SCHEMA/FORGED:"));
    let blocking = entry.residuals.iter().any(|r| r.blocks_headline);
    let product_leak = entry.cheat_classes.iter().any(|cheat| {
        let ev = &cheat.evidence;
        ev.scope == Scope::Product
            && ev.kind == EvidenceKind::Measured
            && ev.n > 0
            && 100.0 * ev.successes as f64 / ev.n as f64 > bar_pct(ev.chance_pct)
    });
    let honest_below = entry.honest.scope == Scope::Product
        && entry.honest.n >= GATE_MIN_N
        && entry.honest.successes < entry.honest.n;
    let pillar_fail = pillars.iter().any(|p| p.verdict == Verdict::Fail);
    let verdict = if reasons.is_empty() && pillars.iter().all(|p| p.verdict == Verdict::Pass) {
        Verdict::Pass
    } else if forged || blocking || product_leak || honest_below || pillar_fail {
        Verdict::Fail
    } else {
        Verdict::Unknown
    };
    BranchVerdict {
        branch: entry.branch.to_string(),
        verdict,
        headline_allowed: verdict == Verdict::Pass,
        anticheat_reasons: reasons,
        pillars,
    }
}

/// Evaluate a registry against the required branches,
/// anti-cheat leg only (`pub(crate)`, see
/// `evaluate_branch_anticheat_only`; diagnostic arithmetic on
/// caller-supplied records, not an attestation; permits are
/// source-bound in [`crate::headline`]). Duplicate entries and
/// missing required branches refuse headline.
pub(crate) fn evaluate_registry_anticheat_only(entries: &[BranchEntry]) -> RegistryVerdict {
    let mut branches = Vec::new();
    let mut seen: Vec<&str> = Vec::new();
    for entry in entries {
        if seen.contains(&entry.branch) {
            branches.push(BranchVerdict {
                branch: entry.branch.to_string(),
                verdict: Verdict::Fail,
                headline_allowed: false,
                anticheat_reasons: vec!["SCHEMA/FORGED: duplicate branch entry".into()],
                pillars: Vec::new(),
            });
            continue;
        }
        seen.push(entry.branch);
        branches.push(evaluate_branch_anticheat_only(entry));
    }
    for required in REQUIRED_BRANCHES {
        if !seen.contains(&required) {
            branches.push(BranchVerdict {
                branch: required.to_string(),
                verdict: Verdict::Fail,
                headline_allowed: false,
                anticheat_reasons: vec!["branch missing from registry".into()],
                pillars: Vec::new(),
            });
        }
    }
    let headline_allowed = !branches.is_empty() && branches.iter().all(|b| b.headline_allowed);
    RegistryVerdict {
        headline_allowed,
        branches,
    }
}

/// Evaluate the shipped [`CURRENT_REGISTRY`], anti-cheat leg
/// only (`pub(crate)`; the public door including the validity
/// leg is [`crate::headline::evaluate_current_registry`]).
#[allow(dead_code)] // crate-internal raw door, tests only by design
pub(crate) fn evaluate_current_registry_anticheat_only() -> RegistryVerdict {
    evaluate_registry_anticheat_only(CURRENT_REGISTRY)
}

/// Whether one named branch passes the anti-cheat leg only
/// (`pub(crate)`; not a headline decision -- the public door
/// including the validity leg and source binding is
/// [`crate::headline::current_headline_allowed`]). Unknown
/// branch names refuse.
#[allow(dead_code)] // crate-internal raw door, tests only by design
pub(crate) fn current_headline_allowed_anticheat_only(branch: &str) -> bool {
    CURRENT_REGISTRY
        .iter()
        .find(|e| e.branch == branch)
        .map(|e| evaluate_branch_anticheat_only(e).headline_allowed)
        .unwrap_or(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    const REQ: &[AttackerClass] = &[
        AttackerClass::TemplateOrComponentBlind,
        AttackerClass::GeneratorAware,
        AttackerClass::PartialIgnore,
        AttackerClass::CopyOrTable,
    ];

    /// A synthetic branch that passes everything; forged variants
    /// mutate one field at a time.
    fn passing() -> BranchEntry {
        BranchEntry {
            branch: "mosaic",
            claim: "synthetic passing claim",
            product_status: ProductStatus::Product,
            cheat_classes: &[
                CheatClass {
                    id: "template",
                    description: "memorized template",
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
                        source: "synthetic test fixture",
                    },
                },
                CheatClass {
                    id: "seed-list",
                    description: "memorized seed list",
                    evidence: CheatEvidence {
                        kind: EvidenceKind::Theorem,
                        scope: Scope::Product,
                        n: 0,
                        successes: 0,
                        ceiling_pct: None,
                        chance_pct: None,
                        fresh_seeds: false,
                        theorem_ref: Some("Synthetic.seed_list_bound"),
                        sorry_free: Some(true),
                        source: "synthetic test fixture",
                    },
                },
            ],
            honest: CountEvidence {
                successes: 400,
                n: 400,
                scope: Scope::Product,
                source: "synthetic test fixture",
            },
            uniqueness_certificate: CertEvidence {
                present: true,
                scope: Scope::Product,
                source: "synthetic test fixture",
            },
            fairness_certificate: CertEvidence {
                present: true,
                scope: Scope::Product,
                source: "synthetic test fixture",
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
                    source: "synthetic test fixture",
                }),
                cost_ratio: Some(CostRatioEvidence {
                    scope: Scope::Product,
                    unit: "description bits",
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
                    source: "synthetic test fixture",
                }),
                fresh_collapse: Some(CollapseEvidence {
                    seen: Some((396, 400)),
                    fresh_successes: 8,
                    fresh_n: 400,
                    chance_pct: Some(0.0),
                    scope: Scope::Product,
                    disjoint_secret_fresh: true,
                    source: "synthetic test fixture",
                }),
            },
            notes: "synthetic",
        }
    }

    #[test]
    fn synthetic_passing_branch_allows_headline() {
        let v = evaluate_branch_anticheat_only(&passing());
        assert_eq!(v.verdict, Verdict::Pass, "{v:?}");
        assert!(v.headline_allowed);
        assert!(v.anticheat_reasons.is_empty());
        assert!(v.pillars.iter().all(|p| p.verdict == Verdict::Pass));
    }

    #[test]
    fn current_registry_refuses_headline_0_of_11() {
        let r = evaluate_current_registry_anticheat_only();
        assert!(!r.headline_allowed);
        assert_eq!(r.branches.len(), 11);
        assert_eq!(r.count(Verdict::Pass), 0);
        assert_eq!(r.count(Verdict::Fail), 10);
        assert_eq!(r.count(Verdict::Unknown), 1);
        let mosaic = r.branches.iter().find(|b| b.branch == "mosaic").unwrap();
        assert_eq!(mosaic.verdict, Verdict::Unknown);
        for b in &r.branches {
            assert!(!b.headline_allowed, "{}", b.branch);
            assert!(!current_headline_allowed_anticheat_only(&b.branch));
            // Cost ratio unmeasured in 11/11: never invented.
            let cost = b.pillars.iter().find(|p| p.pillar == "cost_ratio").unwrap();
            assert_eq!(cost.verdict, Verdict::Unknown, "{}", b.branch);
        }
        assert!(!current_headline_allowed_anticheat_only("no-such-branch"));
    }

    #[test]
    fn current_registry_exact_branch_verdicts() {
        let r = evaluate_current_registry_anticheat_only();
        let got: Vec<(&str, Verdict)> = r
            .branches
            .iter()
            .map(|b| (b.branch.as_str(), b.verdict))
            .collect();
        assert_eq!(
            got,
            vec![
                ("noise", Verdict::Fail),
                ("mixed", Verdict::Fail),
                ("glyph", Verdict::Fail),
                ("distortion", Verdict::Fail),
                ("crosslingual", Verdict::Fail),
                ("relational", Verdict::Fail),
                ("nested", Verdict::Fail),
                ("mosaic", Verdict::Unknown),
                ("READ", Verdict::Fail),
                ("spatial", Verdict::Fail),
                ("semantic", Verdict::Fail),
            ]
        );
        // Every current entry is well-formed (no forged records).
        for e in CURRENT_REGISTRY {
            assert!(
                validate_branch(e).is_empty(),
                "{}: {:?}",
                e.branch,
                validate_branch(e)
            );
        }
    }

    #[test]
    fn forged_understated_ceiling_refused() {
        let mut e = passing();
        let cheats: Vec<CheatClass> = e
            .cheat_classes
            .iter()
            .map(|c| {
                let mut c = *c;
                if c.id == "template" {
                    c.evidence.successes = 400; // 100% stored as 2.0%
                }
                c
            })
            .collect();
        // Leak the fixture so the &'static slices typecheck.
        e.cheat_classes = Box::leak(cheats.into_boxed_slice());
        let v = evaluate_branch_anticheat_only(&e);
        assert_eq!(v.verdict, Verdict::Fail);
        assert!(!v.headline_allowed);
        assert!(v
            .anticheat_reasons
            .iter()
            .any(|r| r.contains("inconsistent")));
    }

    #[test]
    fn forged_successes_over_n_refused() {
        let mut e = passing();
        e.honest.successes = 401;
        let v = evaluate_branch_anticheat_only(&e);
        assert_eq!(v.verdict, Verdict::Fail);
        assert!(v
            .anticheat_reasons
            .iter()
            .any(|r| r.starts_with("SCHEMA/FORGED:")));
    }

    #[test]
    fn forged_theorem_without_ref_or_sorry_free_refused() {
        for (theorem_ref, sorry_free) in [
            (None, Some(true)),
            (Some("X.y"), None),
            (Some("X.y"), Some(false)),
        ] {
            let mut e = passing();
            let cheats: Vec<CheatClass> = e
                .cheat_classes
                .iter()
                .map(|c| {
                    let mut c = *c;
                    if c.id == "seed-list" {
                        c.evidence.theorem_ref = theorem_ref;
                        c.evidence.sorry_free = sorry_free;
                    }
                    c
                })
                .collect();
            e.cheat_classes = Box::leak(cheats.into_boxed_slice());
            let v = evaluate_branch_anticheat_only(&e);
            assert_eq!(v.verdict, Verdict::Fail, "{theorem_ref:?} {sorry_free:?}");
            assert!(!v.headline_allowed);
        }
    }

    #[test]
    fn forged_verdict_residual_declared_nonblocking_refused() {
        let mut e = passing();
        e.residuals = &[Residual {
            id: "sneaky",
            description: "verdict leak declared harmless",
            ceiling_pct: Some(50.0),
            applies_to: "verdict",
            blocks_headline: false,
            source: "synthetic test fixture",
        }];
        let v = evaluate_branch_anticheat_only(&e);
        assert_eq!(v.verdict, Verdict::Fail);
        assert!(v
            .anticheat_reasons
            .iter()
            .any(|r| r.contains("non-blocking")));
    }

    #[test]
    fn forged_empty_source_and_duplicate_ids_refused() {
        let mut e = passing();
        e.honest.source = "  ";
        assert_eq!(evaluate_branch_anticheat_only(&e).verdict, Verdict::Fail);

        let mut e = passing();
        let dup = [e.cheat_classes[0], e.cheat_classes[0]];
        e.cheat_classes = Box::leak(Box::new(dup));
        let v = evaluate_branch_anticheat_only(&e);
        assert_eq!(v.verdict, Verdict::Fail);
        assert!(v
            .anticheat_reasons
            .iter()
            .any(|r| r.contains("duplicate cheat id")));
    }

    #[test]
    fn cheat_class_without_ceiling_or_theorem_refuses() {
        let mut e = passing();
        let cheats: Vec<CheatClass> = e
            .cheat_classes
            .iter()
            .map(|c| {
                let mut c = *c;
                if c.id == "template" {
                    c.evidence.kind = EvidenceKind::None;
                }
                c
            })
            .collect();
        e.cheat_classes = Box::leak(cheats.into_boxed_slice());
        let v = evaluate_branch_anticheat_only(&e);
        assert!(!v.headline_allowed);
        assert!(v
            .anticheat_reasons
            .iter()
            .any(|r| r.contains("no measured ceiling")));
    }

    #[test]
    fn empty_cheat_list_and_prototype_scope_refuse() {
        let mut e = passing();
        e.cheat_classes = &[];
        let v = evaluate_branch_anticheat_only(&e);
        assert!(!v.headline_allowed);
        assert!(v
            .anticheat_reasons
            .iter()
            .any(|r| r.contains("no cheat classes")));

        let mut e = passing();
        e.product_status = ProductStatus::PrototypeFixOnly;
        let v = evaluate_branch_anticheat_only(&e);
        assert!(!v.headline_allowed);
        // Clean prototype evidence is UNKNOWN, not FAIL and not PASS.
        assert_eq!(v.verdict, Verdict::Unknown);
    }

    #[test]
    fn unmeasured_memorization_bar_refuses_as_unknown() {
        let mut e = passing();
        e.memorization.cost_ratio = None;
        let v = evaluate_branch_anticheat_only(&e);
        assert_eq!(v.verdict, Verdict::Unknown);
        assert!(!v.headline_allowed);
        assert!(v.anticheat_reasons.is_empty(), "gate layer alone passes");
    }

    #[test]
    fn blocking_residual_and_missing_certs_refuse() {
        let mut e = passing();
        e.residuals = &[Residual {
            id: "open",
            description: "declared but not cured",
            ceiling_pct: None,
            applies_to: "claim",
            blocks_headline: true,
            source: "synthetic test fixture",
        }];
        assert_eq!(evaluate_branch_anticheat_only(&e).verdict, Verdict::Fail);

        let mut e = passing();
        e.uniqueness_certificate.present = false;
        let v = evaluate_branch_anticheat_only(&e);
        assert!(!v.headline_allowed);
        assert!(v
            .anticheat_reasons
            .iter()
            .any(|r| r.contains("uniqueness certificate missing")));
    }

    #[test]
    fn duplicate_and_missing_registry_branches_refuse() {
        let e = passing();
        let r = evaluate_registry_anticheat_only(&[e, e]);
        assert!(!r.headline_allowed);
        assert!(r
            .branches
            .iter()
            .any(|b| b.anticheat_reasons.iter().any(|x| x.contains("duplicate"))));
        assert!(r
            .branches
            .iter()
            .any(|b| b.anticheat_reasons.iter().any(|x| x.contains("missing"))));
        assert!(!evaluate_registry_anticheat_only(&[]).headline_allowed);
    }

    #[test]
    fn clopper_pearson_upper_matches_reference_values() {
        // 0/200 one-sided 95% upper = 1.49% (teamC REPORT).
        assert!((clopper_pearson_upper_pct(0, 200) - 1.49).abs() < 0.01);
        // 32/400 = 8.0% point but upper95 above 10% (teamC REPORT).
        assert!(clopper_pearson_upper_pct(32, 400) > 10.0);
        assert_eq!(clopper_pearson_upper_pct(400, 400), 100.0);
        assert_eq!(clopper_pearson_upper_pct(0, 0), 100.0);
    }

    #[test]
    fn ceiling_point_at_bar_but_upper_over_tolerance_is_unknown() {
        // 32/400 = 8.00% passes the point bar, upper95 > bar+2pp:
        // insufficient evidence, not a pass.
        let mut e = passing();
        let mut ceiling = e.memorization.ceiling.unwrap();
        ceiling.successes = 32;
        e.memorization.ceiling = Some(ceiling);
        let v = evaluate_branch_anticheat_only(&e);
        let p = v.pillars.iter().find(|p| p.pillar == "ceiling").unwrap();
        assert_eq!(p.verdict, Verdict::Unknown, "{}", p.evidence);
        assert!(!v.headline_allowed);
    }
}
