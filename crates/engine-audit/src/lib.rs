//! Shortcut audit: nine no-global-planning baselines and their gain.
//!
//! **Responsibility.** The shortcut audit (`audit`: nine baselines that solve without global planning -- template, local, greedy, ... -- their scores, and the gain a task gives them; shortcut gain is a lower bound over exactly that named class, never a claim about all shortcuts) `degeneracy` (gate v2: D1/D2v2/D3v2 per task, unconditional D4/D5/D6 + C1 canonical + C2 split-sample conditional per branch; undeclared canonical/surface-key or a short sample is UNKNOWN and refuses, never a silent pass), `headline` (enforced refusal by default: a `HeadlinePermit` is obtainable only on gate PASS plus the branch-validity leg, currently 0/11 so every branch refuses; the CLI/report call site is the coordinator hook named in that module), `branch_validity` (third headline leg: measured construct-validity record per branch -- declared component, named confounds, partial-ablation evidence under the inherited bar; shipped registry honestly Unmeasured 11/11, a gate not a measurement), and `stereotypy` (distribution/collapse metrics over a battery: entropy, duplicates, pairwise similarity), `cluster` (cluster-robust ICC/DEFF/n_eff/cluster-t correction by family; diagnostic-only, headline gate closed), `cluster_branch` (per-branch rho/DEFF/n_eff/SE beside the uniform pooled correction, Satterthwaite combined interval; diagnostic-only, headline gate closed), `manski` (Manski partial-identification attrition bounds on the strict rate beside leaderboard attrition counts; identification-only, width = missing share, no sampling claim, diagnostic-only, headline gate closed), `tost` (TOST equivalence reporting for paired twin/surface differences: three-way EquivalentWithin/Different/Inconclusive verdict at a prespecified margin, replacing naive non-significance; diagnostic-only, headline gate closed), and `eb_pooling` (empirical-Bayes partial pooling of branch rates toward a fitted Beta prior; diagnostic-only, headline gate closed, Bernoulli-only cells refused), `eprocess` (anytime-valid e-processes/e-BH for peeked sequential reporting; diagnostic-only until a per-stream factor premise is discharged, headline gate closed by default), `gtheory` (generalizability-theory variance components over models x branches x seeds: G_random/Phi_random/G_fixed beside alpha, D-study call-allocation table, unbalanced designs refused typed; diagnostic-only, headline gate closed), `anticheat_gate` (the executable anti-cheat + memorization-resistance registry/checker behind `headline`: two evidence layers, both required; shipped registry pass 0/11, fail 11/11, unknown 0/11, headline refused), `dif_twin` (paired surface-renaming DIF contrasts and flag calibration scale; surface non-invariance/false-flag baseline only, never contamination), `identifiability` (exact-integer latent-loading identifiability criteria mirroring `lean/Identifiability.lean`; no real-model loading is measured), `premise_sims` (executable premise-simulation ports bound as tested evidence for four sculpting leaves; model-class arithmetic only, no real-model evidence), and `tier_b_mirrors` (exact-rational mirrors of the Tier B premise-leaf Lean definitions; model-class arithmetic only, correspondence by mirrored definitions + counted checks, not extraction).
//!
//! **Public boundary.** Every module below is `pub mod` (its
//! documented `pub` items are the crate's public surface) except
//! the raw anti-cheat evaluation inside `anticheat_gate`: the
//! `*_anticheat_only` evaluators/reasons/pillars are `pub(crate)`,
//! so no outside caller can evaluate or assemble a raw PASS
//! without the branch-validity leg -- the only public evaluation
//! door is the `headline` re-exports at this crate root. This
//! boundary must not be widened without updating this paragraph
//! and the doc-gate test below in the same change.
//!
//! **Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-text` (plus dev-dependency `engine-generation` for tests). `engine-core` for the model/`CellSet`; `engine-rules` and `engine-verify` to run baselines through the real checker/scorer; `engine-text` (`textgen`) because some baselines read the task description like a model would.
//!
//! **Must not.** Must NOT generate the tasks it audits (that would let the auditor choose its own exam) -- it takes tasks from above.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.
//!
//! **Empty evidence / trust boundary (audit 2026-12-20).**
//! Unlike the newer `no_data`/NaN reports in
//! `engine-complexity::diversity`, an empty battery here is
//! zeroed numeric fields plus an explicit flag ("empty
//! battery: no distribution to measure"); a consumer that
//! reads only the numbers can still mistake "nothing
//! measured" for a measured zero, so check `n_tasks`/flags.
//! Reports are plain data with public fields and are forgeable
//! by literal; they are evidence only when this crate produced
//! them for that exact input.

#![warn(missing_docs)]

/// Headline evaluation entry points that include the
/// branch-validity leg (red C-A04), re-exported at the crate root
/// so the safe path is the shortest path. The raw anti-cheat
/// evaluation and its composite pieces (`*_anticheat_only` in
/// `anticheat_gate`, incl. reasons and memorization pillars)
/// are `pub(crate)` (yellow C-repair2 decision 4, repair3 red
/// C3-21): there is no public evaluation door -- and no public
/// raw composite to assemble one from -- without the validity
/// leg.
pub use headline::{
    current_headline_allowed, evaluate_branch, evaluate_current_registry, evaluate_registry,
};

pub mod anticheat_gate;
pub mod audit;
pub mod branch_validity;
pub mod cluster;
pub mod cluster_branch;
pub mod degeneracy;
pub mod dif_twin;
pub mod eb_pooling;
pub mod eprocess;
pub mod gtheory;
pub mod headline;
pub mod identifiability;
pub mod manski;
pub mod premise_sims;
pub mod stereotypy;
pub mod tier_b_mirrors;
pub mod tost;

#[cfg(test)]
mod doc_gate_tests {
    /// Doc gate (2026-12-29): every `pub mod` in this file must
    /// be named in the crate-level Responsibility documentation
    /// above, so a new module cannot ship undocumented at the
    /// crate boundary (the anticheat_gate/dif_twin/
    /// identifiability/premise_sims/tier_b_mirrors omission).
    #[test]
    fn every_public_module_is_named_in_responsibility_docs() {
        let src = include_str!("lib.rs");
        let (docs, _rest) = src
            .split_once("#![warn(missing_docs)]")
            .expect("lib.rs keeps its crate-doc boundary marker");
        let mut modules = Vec::new();
        for line in src.lines() {
            if let Some(rest) = line.strip_prefix("pub mod ") {
                modules.push(rest.trim_end_matches(';').trim().to_string());
            }
        }
        assert!(!modules.is_empty());
        for m in &modules {
            assert!(
                docs.contains(&format!("`{m}`")),
                "pub mod {m} is not named in the Responsibility docs"
            );
        }
        // The pub(crate) raw-evaluation boundary stays stated.
        assert!(docs.contains("pub(crate)"));
        assert!(docs.contains("anticheat_gate"));
    }
}
