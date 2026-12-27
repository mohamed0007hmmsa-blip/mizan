//! Shortcut audit: nine no-global-planning baselines and their gain.
//!
//! **Responsibility.** The shortcut audit (`audit`: nine baselines that solve without global planning -- template, local, greedy, ... -- their scores, and the gain a task gives them; shortcut gain is a lower bound over exactly that named class, never a claim about all shortcuts) `degeneracy` (gate v2: D1/D2v2/D3v2 per task, unconditional D4/D5/D6 + C1 canonical + C2 split-sample conditional per branch; undeclared canonical/surface-key or a short sample is UNKNOWN and refuses, never a silent pass), `headline` (enforced refusal by default: a `HeadlinePermit` is obtainable only on gate PASS, currently 0/11 so every branch refuses; the CLI/report call site is the coordinator hook named in that module), and `stereotypy` (distribution/collapse metrics over a battery: entropy, duplicates, pairwise similarity), `cluster` (cluster-robust ICC/DEFF/n_eff/cluster-t correction by family; diagnostic-only, headline gate closed), `cluster_branch` (per-branch rho/DEFF/n_eff/SE beside the uniform pooled correction, Satterthwaite combined interval; diagnostic-only, headline gate closed), `manski` (Manski partial-identification attrition bounds on the strict rate beside leaderboard attrition counts; identification-only, width = missing share, no sampling claim, diagnostic-only, headline gate closed), `tost` (TOST equivalence reporting for paired twin/surface differences: three-way EquivalentWithin/Different/Inconclusive verdict at a prespecified margin, replacing naive non-significance; diagnostic-only, headline gate closed), and `eb_pooling` (empirical-Bayes partial pooling of branch rates toward a fitted Beta prior; diagnostic-only, headline gate closed, Bernoulli-only cells refused), `eprocess` (anytime-valid e-processes/e-BH for peeked sequential reporting; diagnostic-only until a per-stream factor premise is discharged, headline gate closed by default), `gtheory` (generalizability-theory variance components over models x branches x seeds: G_random/Phi_random/G_fixed beside alpha, D-study call-allocation table, unbalanced designs refused typed; diagnostic-only, headline gate closed).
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

pub mod anticheat_gate;
pub mod audit;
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
