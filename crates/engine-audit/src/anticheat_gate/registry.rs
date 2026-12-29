//! Current anti-cheat + memorization registry (2026-12-25 evidence).
//!
//! Populated mechanically from the two source registries so counts
//! and sources cannot drift in transcription:
//! `mizan-anticheat-method-20261225/team3-gate/branches.json`
//! (itself from `mizan-redblue-20261225/SYNTHESIS.md` + team
//! reports; prototype fixes recorded as prototype/diagnostic,
//! never as product) and
//! `mizan-memorization-proof-20261225/teamC-bars/branches.json`.
//! Unknown stays unknown: cost-ratio series are unmeasured in
//! 11/11 branches, seen-set baselines are absent, ceiling
//! `product_size` is false everywhere (no source records
//! measurement at product maximum size), and mosaic honest /
//! certificate records are missing rather than invented.

use super::{
    AttackerClass, BranchEntry, CeilingEvidence, CertEvidence, CheatClass, CheatEvidence,
    CollapseEvidence, CountEvidence, EvidenceKind, MemorizationEvidence, ProductStatus, Residual,
    Scope,
};

/// The 11 branches with their 2026-12-25 evidence. Evaluates to
/// 0/11 PASS, 10/11 FAIL, 1/11 UNKNOWN (mosaic): headline refused
/// for every branch. `static`, not `const` (yellow C-repair2
/// decision 3): pointer identity for source binding must hold
/// across crate boundaries, not depend on how the compiler
/// materializes a `const`. Entries/evidence/verdicts unchanged.
pub static CURRENT_REGISTRY: &[BranchEntry] = &[
    BranchEntry {
        branch: "noise",
        claim: "noise/interleaved-symbol decoding + composed operators",
        product_status: ProductStatus::Diagnostic,
        cheat_classes: &[
            CheatClass {
                id: "memorized-template-v1", description: "template solver with memorized 48-word vocab / 11 forms on product v1",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 250, successes: 250,
                    ceiling_pct: Some(100.0), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md",
                },
            },
            CheatClass {
                id: "partial-ablation-v4", description: "worst partial-ignore ablation (read 2 of 3 ops, guess last) on v4 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 1000, successes: 66,
                    ceiling_pct: Some(6.6), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
                },
            },
            CheatClass {
                id: "component-blind-template", description: "memorized phrasing-table solver, zero language semantics, on v4 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 1000, successes: 1000,
                    ceiling_pct: Some(100.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 1000, n: 1000, scope: Scope::Prototype, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md (honest 1000/1000, crosslingual 1200/1200)" },
        uniqueness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 language: certificate re-derivation 1000/1000 (1200/1200 crosslingual); product v2 diagnostic cert 200/branch, not headline" },
        fairness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 language: fairness phrases 1000/1000 prototype; product fairness cert not headline-registered for v4" },
        residuals: &[
            Residual {
                id: "component-blind-template", description: "component-blind template solver still 100% on v4 prototype: measured capability is fresh-lexicon binding + 3-operator composition, NOT language comprehension/rule-reading; claim must be narrowed/renamed or semantics redesigned",
                ceiling_pct: Some(100.0), applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
            },
            Residual {
                id: "v4-not-in-product", description: "language v4 fix (3 composed ops, lexicon 24, 16 fresh op definitions/task) is an isolated prototype; product v2 is diagnostic/non-headline; re-measure at product sizes after integration",
                ceiling_pct: None, applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/SYNTHESIS.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::TemplateOrComponentBlind, measured_classes: &[AttackerClass::TemplateOrComponentBlind],
                successes: 250, n: 250, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md via anticheat team3 branches.json cheat class memorized-template-v1",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 250, fresh_n: 250,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "v1 product leak; v2 resisted cheap solvers 0/200 and is integrated diagnostic only; v4 ablation gate passes in prototype (worst <=6.60%) but is NOT product.",
    },
    BranchEntry {
        branch: "mixed",
        claim: "mixed-language frame + composed operators",
        product_status: ProductStatus::Diagnostic,
        cheat_classes: &[
            CheatClass {
                id: "memorized-template-v1", description: "template solver with memorized 48-word vocab / 11 forms on product v1",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 250, successes: 246,
                    ceiling_pct: Some(98.4), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md",
                },
            },
            CheatClass {
                id: "partial-ablation-v4", description: "worst partial-ignore ablation (read 2 of 3 ops, guess last) on v4 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 1000, successes: 63,
                    ceiling_pct: Some(6.3), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
                },
            },
            CheatClass {
                id: "component-blind-template", description: "memorized phrasing-table solver, zero language semantics, on v4 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 1000, successes: 1000,
                    ceiling_pct: Some(100.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 1000, n: 1000, scope: Scope::Prototype, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md (honest 1000/1000, crosslingual 1200/1200)" },
        uniqueness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 language: certificate re-derivation 1000/1000 (1200/1200 crosslingual); product v2 diagnostic cert 200/branch, not headline" },
        fairness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 language: fairness phrases 1000/1000 prototype; product fairness cert not headline-registered for v4" },
        residuals: &[
            Residual {
                id: "component-blind-template", description: "component-blind template solver still 100% on v4 prototype: measured capability is fresh-lexicon binding + 3-operator composition, NOT language comprehension/rule-reading; claim must be narrowed/renamed or semantics redesigned",
                ceiling_pct: Some(100.0), applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
            },
            Residual {
                id: "v4-not-in-product", description: "language v4 fix (3 composed ops, lexicon 24, 16 fresh op definitions/task) is an isolated prototype; product v2 is diagnostic/non-headline; re-measure at product sizes after integration",
                ceiling_pct: None, applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/SYNTHESIS.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::TemplateOrComponentBlind, measured_classes: &[AttackerClass::TemplateOrComponentBlind],
                successes: 246, n: 250, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md via anticheat team3 branches.json cheat class memorized-template-v1",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 246, fresh_n: 250,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "v1 product leak; v2 resisted cheap solvers 0/200 and is integrated diagnostic only; v4 ablation gate passes in prototype (worst <=6.60%) but is NOT product.",
    },
    BranchEntry {
        branch: "glyph",
        claim: "glyph transform + ink-coupled frame execution",
        product_status: ProductStatus::PrototypeFixOnly,
        cheat_classes: &[
            CheatClass {
                id: "composed-cheap-product", description: "composed cheap tricks / guaranteed skeleton on product branch",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 200, successes: 200,
                    ceiling_pct: Some(100.0), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md",
                },
            },
            CheatClass {
                id: "best-red2-vs-blue2-prototype", description: "best red2/held-out strategy against blue2 prototype fix",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 200, successes: 0,
                    ceiling_pct: Some(0.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 200, n: 200, scope: Scope::Prototype, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md" },
        uniqueness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 drawing: witness-verified multiplicity floors + exact uniqueness audit per issued task, prototype sizes" },
        fairness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 drawing: honest/red solvers prompt-only in prototype; product fairness cert for fixed generator not registered" },
        residuals: &[
            Residual {
                id: "prototype-smaller-than-product", description: "blue2 fix measured at prototype sizes smaller than product; refusal rates/runtimes at product sizes unmeasured; re-run red attacks at product sizes after integration before any product claim",
                ceiling_pct: None, applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/SYNTHESIS.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::CopyOrTable, measured_classes: &[AttackerClass::CopyOrTable],
                successes: 200, n: 200, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md via anticheat team3 branches.json cheat class composed-cheap-product",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 200, fresh_n: 200,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "Product branch leaked 200/200 (red1); blue2 prototype fix holds red <=8% (see cheat class) with honest 200/200, but fix is NOT in product.",
    },
    BranchEntry {
        branch: "distortion",
        claim: "donor-letter distortion recovery + composed operators",
        product_status: ProductStatus::Diagnostic,
        cheat_classes: &[
            CheatClass {
                id: "memorized-template-v1", description: "template solver with memorized 48-word vocab / 11 forms on product v1",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 250, successes: 242,
                    ceiling_pct: Some(96.8), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md",
                },
            },
            CheatClass {
                id: "partial-ablation-v4", description: "worst partial-ignore ablation (read 2 of 3 ops, guess last) on v4 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 1000, successes: 62,
                    ceiling_pct: Some(6.2), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
                },
            },
            CheatClass {
                id: "component-blind-template", description: "memorized phrasing-table solver, zero language semantics, on v4 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 1000, successes: 1000,
                    ceiling_pct: Some(100.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 1000, n: 1000, scope: Scope::Prototype, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md (honest 1000/1000, crosslingual 1200/1200)" },
        uniqueness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 language: certificate re-derivation 1000/1000 (1200/1200 crosslingual); product v2 diagnostic cert 200/branch, not headline" },
        fairness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 language: fairness phrases 1000/1000 prototype; product fairness cert not headline-registered for v4" },
        residuals: &[
            Residual {
                id: "component-blind-template", description: "component-blind template solver still 100% on v4 prototype: measured capability is fresh-lexicon binding + 3-operator composition, NOT language comprehension/rule-reading; claim must be narrowed/renamed or semantics redesigned",
                ceiling_pct: Some(100.0), applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
            },
            Residual {
                id: "v4-not-in-product", description: "language v4 fix (3 composed ops, lexicon 24, 16 fresh op definitions/task) is an isolated prototype; product v2 is diagnostic/non-headline; re-measure at product sizes after integration",
                ceiling_pct: None, applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/SYNTHESIS.md",
            },
            Residual {
                id: "donor-single-token-guess", description: "donor letter guessed 183/1000=18.3% from a single token alone, but verdict/content score without content is 0; subcomponent floor, not a verdict leak",
                ceiling_pct: Some(18.3), applies_to: "subcomponent", blocks_headline: false, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::TemplateOrComponentBlind, measured_classes: &[AttackerClass::TemplateOrComponentBlind],
                successes: 242, n: 250, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md via anticheat team3 branches.json cheat class memorized-template-v1",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 242, fresh_n: 250,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "v1 product leak; v2 resisted cheap solvers 0/200 and is integrated diagnostic only; v4 ablation gate passes in prototype (worst <=6.60%) but is NOT product.",
    },
    BranchEntry {
        branch: "crosslingual",
        claim: "cross-lingual (ar/en/de) binding + composed operators",
        product_status: ProductStatus::Diagnostic,
        cheat_classes: &[
            CheatClass {
                id: "memorized-template-v1", description: "template solver with memorized 48-word vocab / 11 forms on product v1",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 250, successes: 242,
                    ceiling_pct: Some(96.8), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md",
                },
            },
            CheatClass {
                id: "partial-ablation-v4", description: "worst partial-ignore ablation (read 2 of 3 ops, guess last) on v4 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 1200, successes: 79,
                    ceiling_pct: Some(6.58), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
                },
            },
            CheatClass {
                id: "component-blind-template", description: "memorized phrasing-table solver, zero language semantics, on v4 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 1200, successes: 1200,
                    ceiling_pct: Some(100.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 1200, n: 1200, scope: Scope::Prototype, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md (honest 1000/1000, crosslingual 1200/1200)" },
        uniqueness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 language: certificate re-derivation 1000/1000 (1200/1200 crosslingual); product v2 diagnostic cert 200/branch, not headline" },
        fairness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 language: fairness phrases 1000/1000 prototype; product fairness cert not headline-registered for v4" },
        residuals: &[
            Residual {
                id: "component-blind-template", description: "component-blind template solver still 100% on v4 prototype: measured capability is fresh-lexicon binding + 3-operator composition, NOT language comprehension/rule-reading; claim must be narrowed/renamed or semantics redesigned",
                ceiling_pct: Some(100.0), applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/blue2/teamA-language/REPORT.md",
            },
            Residual {
                id: "v4-not-in-product", description: "language v4 fix (3 composed ops, lexicon 24, 16 fresh op definitions/task) is an isolated prototype; product v2 is diagnostic/non-headline; re-measure at product sizes after integration",
                ceiling_pct: None, applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/SYNTHESIS.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::TemplateOrComponentBlind, measured_classes: &[AttackerClass::TemplateOrComponentBlind],
                successes: 242, n: 250, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md via anticheat team3 branches.json cheat class memorized-template-v1",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 242, fresh_n: 250,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamA-language/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "v1 product leak; v2 resisted cheap solvers 0/200 and is integrated diagnostic only; v4 ablation gate passes in prototype (worst <=6.60%) but is NOT product.",
    },
    BranchEntry {
        branch: "relational",
        claim: "relational constraint execution (prototype claim narrowed to order-chain execution + clue reading)",
        product_status: ProductStatus::PrototypeFixOnly,
        cheat_classes: &[
            CheatClass {
                id: "composed-cheap-product", description: "composed cheap tricks / guaranteed skeleton on product branch",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 200, successes: 200,
                    ceiling_pct: Some(100.0), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md",
                },
            },
            CheatClass {
                id: "best-red2-vs-blue2-prototype", description: "best red2/held-out strategy against blue2 prototype fix",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 200, successes: 12,
                    ceiling_pct: Some(6.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md",
                },
            },
            CheatClass {
                id: "generator-aware-compact-reconstruction", description: "generator-aware compact/MAP reconstruction of the chain (planted-template prior) on blue2 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 200, successes: 200,
                    ceiling_pct: Some(100.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 200, n: 200, scope: Scope::Prototype, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md" },
        uniqueness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 drawing: witness-verified multiplicity floors + exact uniqueness audit per issued task, prototype sizes" },
        fairness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 drawing: honest/red solvers prompt-only in prototype; product fairness cert for fixed generator not registered" },
        residuals: &[
            Residual {
                id: "prototype-smaller-than-product", description: "blue2 fix measured at prototype sizes smaller than product; refusal rates/runtimes at product sizes unmeasured; re-run red attacks at product sizes after integration before any product claim",
                ceiling_pct: None, applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/SYNTHESIS.md",
            },
            Residual {
                id: "compact-reconstruction-100", description: "relational chain reconstruction with generator prior = 200/200; gating it refuses ~100%; claim narrowed to order-chain execution, not generic coupled constraint search",
                ceiling_pct: Some(100.0), applies_to: "verdict", blocks_headline: true, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::GeneratorAware, measured_classes: &[AttackerClass::GeneratorAware],
                successes: 200, n: 200, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md via anticheat team3 branches.json cheat class composed-cheap-product",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 200, fresh_n: 200,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "Product branch leaked 200/200 (red1); blue2 prototype fix holds red <=8% (see cheat class) with honest 200/200, but fix is NOT in product.",
    },
    BranchEntry {
        branch: "nested",
        claim: "nested chained-layer execution",
        product_status: ProductStatus::PrototypeFixOnly,
        cheat_classes: &[
            CheatClass {
                id: "composed-cheap-product", description: "composed cheap tricks / guaranteed skeleton on product branch",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 200, successes: 200,
                    ceiling_pct: Some(100.0), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md",
                },
            },
            CheatClass {
                id: "best-red2-vs-blue2-prototype", description: "best red2/held-out strategy against blue2 prototype fix",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 200, successes: 0,
                    ceiling_pct: Some(0.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 200, n: 200, scope: Scope::Prototype, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md" },
        uniqueness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 drawing: witness-verified multiplicity floors + exact uniqueness audit per issued task, prototype sizes" },
        fairness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 drawing: honest/red solvers prompt-only in prototype; product fairness cert for fixed generator not registered" },
        residuals: &[
            Residual {
                id: "prototype-smaller-than-product", description: "blue2 fix measured at prototype sizes smaller than product; refusal rates/runtimes at product sizes unmeasured; re-run red attacks at product sizes after integration before any product claim",
                ceiling_pct: None, applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/SYNTHESIS.md",
            },
            Residual {
                id: "blue1-independent-layers", description: "blue1 prototype independent-layer guessing was 11/200=5.5% (under 8% bar, nonzero); blue2 prototype 0/200; product-size re-measure still owed",
                ceiling_pct: Some(5.5), applies_to: "verdict", blocks_headline: false, source: "mizan-redblue-20261225/blue1/teamB-drawing/REPORT.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::CopyOrTable, measured_classes: &[AttackerClass::CopyOrTable],
                successes: 200, n: 200, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md via anticheat team3 branches.json cheat class composed-cheap-product",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 200, fresh_n: 200,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "Product branch leaked 200/200 (red1); blue2 prototype fix holds red <=8% (see cheat class) with honest 200/200, but fix is NOT in product.",
    },
    BranchEntry {
        branch: "mosaic",
        claim: "interlocked mosaic rule execution (mechanism+weave+colour per cell)",
        product_status: ProductStatus::Product,
        cheat_classes: &[
            CheatClass {
                id: "partial-law-strategies", description: "constant fill / colour-law-without-class / checkerboard palette partial-law strategies on product",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 200, successes: 0,
                    ceiling_pct: Some(0.0), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 0, n: 0, scope: Scope::Product, source: "no honest-solver product measurement in redblue evidence (not invented here)" },
        uniqueness_certificate: CertEvidence { present: false, scope: Scope::Product, source: "no uniqueness-certificate record for mosaic in redblue evidence supplied to this registry" },
        fairness_certificate: CertEvidence { present: false, scope: Scope::Product, source: "no fairness-certificate record for mosaic in redblue evidence supplied to this registry" },
        residuals: &[
            Residual {
                id: "form-gaming-note", description: "any well-formed token grid scores form 0.99 at content ~0; form must never be reported without content; scorer-side cap is an unmeasured proposal",
                ceiling_pct: None, applies_to: "subcomponent", blocks_headline: false, source: "mizan-redblue-20261225/blue1/teamB-drawing/REPORT.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::PartialIgnore, measured_classes: &[AttackerClass::PartialIgnore],
                successes: 0, n: 200, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md via anticheat team3 branches.json cheat class partial-law-strategies",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 0, fresh_n: 200,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "Only branch that resisted red1 in product (0/200, best mean content 0.0073). Fails this gate on missing honest/cert evidence records, NOT on a leak; supplying product honest>=200 + cert records could flip it.",
    },
    BranchEntry {
        branch: "READ",
        claim: "shortest taught-format description regenerating the drawing exactly; economy vs canonical reference",
        product_status: ProductStatus::PrototypeFixOnly,
        cheat_classes: &[
            CheatClass {
                id: "literal-copy-product", description: "literal copy / untaught legacy rules on product READ (verdict-correct 240/240, economy 0.8355 vs taught 0.3873)",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 240, successes: 240,
                    ceiling_pct: Some(100.0), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamC-read-scorer/REPORT.md",
                },
            },
            CheatClass {
                id: "untaught-rules-blue2", description: "code-aware untaught-rule encoder vs blue2 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 240, successes: 0,
                    ceiling_pct: Some(0.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamC-read-scorer/REPORT.md",
                },
            },
            CheatClass {
                id: "transcription-gated-blue2", description: "worst dumb transcription encoder, gated discriminating denominator 8/226, blue2 prototype",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 226, successes: 8,
                    ceiling_pct: Some(3.54), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamC-read-scorer/REPORT.md",
                },
            },
            CheatClass {
                id: "forged-leaderboard-blue2", description: "forged leaderboard batches accepted by blue2 official-batch validator",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 240, successes: 0,
                    ceiling_pct: Some(0.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamC-read-scorer/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 240, n: 240, scope: Scope::Prototype, source: "mizan-redblue-20261225/blue2/teamC-read-scorer/REPORT.md (honest correctness 240/240; gated honest encoder only 60/226, declared)" },
        uniqueness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 READ: discriminating-task denominator + search canonical reference; canonical not proven absolute minimum" },
        fairness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 READ: full-grammar allowlist + declared equivalences; prompt must state full form at integration" },
        residuals: &[
            Residual {
                id: "mechanical-compression-reference", description: "mechanical search still genuinely compresses (213/226 gated discriminating, economy2 0.9841, len ratio 1.0190); genuine compression not cheating, but canonical reference is shortest over declared search space, not proven optimal; economy claim bounded accordingly",
                ceiling_pct: None, applies_to: "economy", blocks_headline: true, source: "mizan-redblue-20261225/blue2/teamC-read-scorer/REPORT.md",
            },
            Residual {
                id: "row-only-validator-forgery", description: "row-only leaderboard validation still accepts consistent forgery 240/240 in prototype; only official-batch admission may headline, and product parser still has old holes until integration",
                ceiling_pct: Some(100.0), applies_to: "verdict", blocks_headline: true, source: "mizan-redblue-20261225/blue2/teamC-read-scorer/REPORT.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::CopyOrTable, measured_classes: &[AttackerClass::CopyOrTable],
                successes: 240, n: 240, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamC-read-scorer/REPORT.md via anticheat team3 branches.json cheat class literal-copy-product",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 240, fresh_n: 240,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamC-read-scorer/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "Product READ leaked (copy 240/240, forged rows economy 999); blue2 fixes are isolated prototype, NOT product.",
    },
    BranchEntry {
        branch: "spatial",
        claim: "spatial symmetry/givens/exclusion execution",
        product_status: ProductStatus::PrototypeFixOnly,
        cheat_classes: &[
            CheatClass {
                id: "composed-cheap-product", description: "composed cheap tricks / guaranteed skeleton on product branch",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 200, successes: 200,
                    ceiling_pct: Some(100.0), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md",
                },
            },
            CheatClass {
                id: "best-red2-vs-blue2-prototype", description: "best red2/held-out strategy against blue2 prototype fix",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 200, successes: 1,
                    ceiling_pct: Some(0.5), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 200, n: 200, scope: Scope::Prototype, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md" },
        uniqueness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 drawing: witness-verified multiplicity floors + exact uniqueness audit per issued task, prototype sizes" },
        fairness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 drawing: honest/red solvers prompt-only in prototype; product fairness cert for fixed generator not registered" },
        residuals: &[
            Residual {
                id: "prototype-smaller-than-product", description: "blue2 fix measured at prototype sizes smaller than product; refusal rates/runtimes at product sizes unmeasured; re-run red attacks at product sizes after integration before any product claim",
                ceiling_pct: None, applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/SYNTHESIS.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::CopyOrTable, measured_classes: &[AttackerClass::CopyOrTable],
                successes: 200, n: 200, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md via anticheat team3 branches.json cheat class composed-cheap-product",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 200, fresh_n: 200,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "Product branch leaked 200/200 (red1); blue2 prototype fix holds red <=8% (see cheat class) with honest 200/200, but fix is NOT in product.",
    },
    BranchEntry {
        branch: "semantic",
        claim: "semantic glyph rendering execution",
        product_status: ProductStatus::PrototypeFixOnly,
        cheat_classes: &[
            CheatClass {
                id: "composed-cheap-product", description: "composed cheap tricks / guaranteed skeleton on product branch",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Product, n: 200, successes: 200,
                    ceiling_pct: Some(100.0), chance_pct: Some(0.0), fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md",
                },
            },
            CheatClass {
                id: "best-red2-vs-blue2-prototype", description: "best red2/held-out strategy against blue2 prototype fix",
                evidence: CheatEvidence {
                    kind: EvidenceKind::Measured, scope: Scope::Prototype, n: 200, successes: 0,
                    ceiling_pct: Some(0.0), chance_pct: None, fresh_seeds: true,
                    theorem_ref: None, sorry_free: None, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md",
                },
            },
        ],
        honest: CountEvidence { successes: 200, n: 200, scope: Scope::Prototype, source: "mizan-redblue-20261225/blue2/teamB-drawing/REPORT.md" },
        uniqueness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 drawing: witness-verified multiplicity floors + exact uniqueness audit per issued task, prototype sizes" },
        fairness_certificate: CertEvidence { present: true, scope: Scope::Prototype, source: "blue2 drawing: honest/red solvers prompt-only in prototype; product fairness cert for fixed generator not registered" },
        residuals: &[
            Residual {
                id: "prototype-smaller-than-product", description: "blue2 fix measured at prototype sizes smaller than product; refusal rates/runtimes at product sizes unmeasured; re-run red attacks at product sizes after integration before any product claim",
                ceiling_pct: None, applies_to: "claim", blocks_headline: true, source: "mizan-redblue-20261225/SYNTHESIS.md",
            },
        ],
        memorization: MemorizationEvidence {
            required_classes: &[AttackerClass::TemplateOrComponentBlind, AttackerClass::GeneratorAware, AttackerClass::PartialIgnore, AttackerClass::CopyOrTable],
            inapplicable_classes: &[],
            ceiling: Some(CeilingEvidence {
                attacker_class: AttackerClass::CopyOrTable, measured_classes: &[AttackerClass::CopyOrTable],
                successes: 200, n: 200, chance_pct: Some(0.0), scope: Scope::Product,
                fresh_secret_seeds: true, product_size: false, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md via anticheat team3 branches.json cheat class composed-cheap-product",
            }),
            cost_ratio: None, // unmeasured in 11/11 branches; never invented
            fresh_collapse: Some(CollapseEvidence {
                seen: None, fresh_successes: 200, fresh_n: 200,
                chance_pct: Some(0.0), scope: Scope::Product, disjoint_secret_fresh: true, source: "mizan-redblue-20261225/red1/teamB-drawing/REPORT.md (fresh record only; seen-set baseline absent from redblue/anticheat files)",
            }),
        },
        notes: "Product branch leaked 200/200 (red1); blue2 prototype fix holds red <=8% (see cheat class) with honest 200/200, but fix is NOT in product.",
    },
];
